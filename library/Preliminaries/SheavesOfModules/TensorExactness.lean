/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/TensorExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
import Preliminaries.Tags.StacksAttribute

/-!
# Right exactness of tensor products of modules on a ringed space

Tensoring an exact sequence of modules on a ringed space with a fixed module preserves
exactness at the middle and right terms.

## Main results

* `AlgebraicGeometry.SheafOfModules.tensorSheafMap_epi`: tensoring an epimorphism gives an
  epimorphism.

## Implementation notes

The assertion that the resulting sequence ending in zero is exact is split into its two
standard categorical components: exactness of the induced short complex, and epimorphicity of
its second map. Since the tensor product of modules on a ringed space is a bifunctorial
construction rather than an endofunctor, the first component also supplies the proof that the
two induced maps compose to zero.

Both components are checked pointwise. The stalk criterion for exactness reduces them to
right exactness of the tensor product of modules over the local ring at a point, transported
along the canonical isomorphism between the stalk of a tensor product and the tensor product
of the stalks.

## References

* [Stacks Project, Tag 01CC](https://stacks.math.columbia.edu/tag/01CC)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.SheafOfModules

open DCAG.SheafOfModules.TensorStalkRingedSpace

attribute [local implicit_reducible] DCAG.SheafOfModules.Tensor.sheafTensor
  PresheafOfModules.tensorObj TopCat.Presheaf.IsSheaf

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- Tensoring the zero morphism of modules on a ringed space with any morphism gives the
zero morphism. The ringed space is explicit, because it is not determined by the morphism
when the module is presented over a sheaf of rings obtained some other way. -/
lemma tensorSheafMap_zero_left (X : AlgebraicGeometry.RingedSpace.{u, u})
    {F F' G G' : _root_.SheafOfModules.{u} (structureSheafRing X)} (ψ : G ⟶ G') :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
        (((0 : F ⟶ F'), ψ) : (_, _) ⟶ (_, _))) = 0 := by
  refine (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map
    (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}) (0 : F ⟶ F') ψ).trans ?_
  rw [show (0 : F ⟶ F').val = 0 from rfl, PresheafOfModules.tensorHom_zero_left]
  exact CategoryTheory.Functor.map_zero _ _ _

/-- The second map of a stalk complex vanishes as soon as the second map of the complex it
comes from does. -/
private lemma stalkShortComplex_g_zero
    (S : ShortComplex (_root_.SheafOfModules.{u} (structureSheafRing X)))
    (h : S.g = 0) (x : X.carrier) :
    (stalkShortComplex (structureSheafRing X) S x).g = 0 := by
  change (stalkAddCommGroupFunctor (structureSheafRing X) x).map S.g = 0
  rw [h, Functor.map_zero]

/-- A morphism of sheaves of modules is an epimorphism iff it is surjective on all stalks. -/
private lemma epi_iff_surjective_stalkMapL
    {F₂ F₃ : _root_.SheafOfModules.{u} (structureSheafRing X)} (g : F₂ ⟶ F₃) :
    Epi g ↔ ∀ x : X.carrier, Function.Surjective (stalkMapL X F₂.val F₃.val g.val x) := by
  let S := ShortComplex.mk g (0 : F₃ ⟶ F₃) Limits.comp_zero
  rw [← S.exact_iff_epi rfl, exact_iff_stalkShortComplex_exact (structureSheafRing X) S]
  refine forall_congr' fun x => ?_
  rw [(stalkShortComplex (structureSheafRing X) S x).exact_iff_epi
    (stalkShortComplex_g_zero S rfl x), AddCommGrpCat.epi_iff_surjective]
  rfl

/-- An epimorphism of sheaves of modules is surjective on stalks. -/
private lemma stalk_epi_surjective
    {F₂ F₃ : _root_.SheafOfModules.{u} (structureSheafRing X)}
    (g : F₂ ⟶ F₃) [Epi g] (x : X.carrier) :
    Function.Surjective (stalkMapL X F₂.val F₃.val g.val x) :=
  (epi_iff_surjective_stalkMapL g).1 inferInstance x

/-- The canonical isomorphism between the stalk of a tensor product and the tensor product of
the stalks is natural in the first argument. -/
private lemma stalk_tensor_sheafMap
    {F F' G : _root_.SheafOfModules.{u} (structureSheafRing X)}
    (f : F ⟶ F') (x : X.carrier)
    (z : grpStalk X ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (F)).obj (G))).val x) :
    LinearMap.rTensor (grpStalk X G.val x) (stalkMapL X F.val F'.val f.val x)
        ((tensorStalkIso X x F G) z) =
      (tensorStalkIso X x F' G)
        (stalkMapL X
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (F)).obj (G))).val
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (F')).obj (G))).val
          (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
              ((f, (𝟙 G)) : (_, _) ⟶ (_, _)))).val x z) := by
  let tensorStalkModule := stalkModule X
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj F).obj G).val x
  let idG : G ⟶ G := 𝟙 G
  have h := tensorStalkIso_natural X x F G F' G f idG
  have hid : stalkMapL X G.val G.val
      idG.val x = LinearMap.id := by
    ext z
    change DCAG.SheafOfModules.TensorStalkRingedSpace.stalkMap X G.val G.val idG.val x z = z
    simp [DCAG.SheafOfModules.TensorStalkRingedSpace.stalkMap, idG]
    rfl
  have hz := LinearMap.congr_fun h z
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, hid, ← LinearMap.rTensor_def] at hz

/-- Tensoring an epimorphism on the right by a module is surjective on stalks. -/
private lemma stalk_tensor_epi_surjective
    {F F' : _root_.SheafOfModules.{u} (structureSheafRing X)}
    (f : F ⟶ F') [Epi f] (G : _root_.SheafOfModules.{u} (structureSheafRing X))
    (x : X.carrier) :
    Function.Surjective (stalkMapL X
      ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (F)).obj (G))).val
      ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u})).obj (F')).obj (G))).val
      (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
          ((f, (𝟙 G)) : (_, _) ⟶ (_, _)))).val x) := by
  intro y
  obtain ⟨z, hz⟩ := LinearMap.rTensor_surjective (grpStalk X G.val x)
    (stalk_epi_surjective f x) (tensorStalkIso X x F' G y)
  refine ⟨(tensorStalkIso X x F G).symm z, (tensorStalkIso X x F' G).injective ?_⟩
  have hnat := stalk_tensor_sheafMap f x ((tensorStalkIso X x F G).symm z)
  rw [LinearEquiv.apply_symm_apply] at hnat
  exact hnat.symm.trans hz

/-- Tensoring an epimorphism of `O_X`-modules on the right by an
`O_X`-module gives an epimorphism. -/
@[stacks 01CC "exactness at the right term", instance]
theorem tensorSheafMap_epi
    {F₂ F₃ : _root_.SheafOfModules.{u} (structureSheafRing X)}
    (G : _root_.SheafOfModules.{u} (structureSheafRing X)) (g : F₂ ⟶ F₃) [Epi g] :
    Epi (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      (⟨X.presheaf, X.IsSheaf⟩ : Sheaf (JX X) CommRingCat.{u}))).map
        ((g, (𝟙 G)) : (_, _) ⟶ (_, _)))) := by
  exact (epi_iff_surjective_stalkMapL _).2 (stalk_tensor_epi_surjective g G)

end AlgebraicGeometry.SheafOfModules
