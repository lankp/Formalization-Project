/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/TensorHomInterchange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CompositionFunctoriality
public import Preliminaries.CohomologyOnSites.InternalHom.DiagonalMorphism
import Preliminaries.Tags.StacksAttribute

/-!
# The interchange morphism `Tot(K ⊗ SheafHom(M, L)) ⟶ SheafHom(M, Tot(K ⊗ L))`

Let `(C, O)` be a ringed site and let `K`, `L`, `M` be complexes of `O`-modules. The morphism takes
`x ⊗ φ` to `m ↦ x ⊗ φ(m)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.tensorHomInterchange`: the morphism.

## Main results

* `AlgebraicGeometry.RingedSite.tensorHomInterchange_applyHomSection`: its values.
* `AlgebraicGeometry.RingedSite.tensorHomInterchange_natural`: it is natural in the three complexes.

## References

* [Stacks Project, Tag 0BYT](https://stacks.math.columbia.edu/tag/0BYT)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

/-- A morphism `Tot(A ⊗ B) ⟶ SheafHom(Z, W)` is determined by the values of the images of the
sections `x ⊗ y`. -/
lemma tensorTotalHomSection_ext
    {A B Z W : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    {α β : tensorTotal X A B ⟶ (sheafHomComplex X Z W).obj}
    (h : ∀ (U V : X.C) (i : V ⟶ U) (t r a q : ℤ) (haq : a + (t + r) = q)
      (x : (A.X t).val.obj (op U)) (y : (B.X r).val.obj (op U)) (z : (Z.X a).val.obj (op V)),
      applyHomSectionOver X (sheafHomComplex X Z W) U V i (t + r) a q haq
          ((α.f (t + r)).val.app (op U) (tensorTotalSection X A B U t r x y)) z =
        applyHomSectionOver X (sheafHomComplex X Z W) U V i (t + r) a q haq
          ((β.f (t + r)).val.app (op U) (tensorTotalSection X A B U t r x y)) z) :
    α = β :=
  tensorTotal_hom_ext X fun U t r x y ↦
    homSection_ext X (sheafHomComplex X Z W) U (t + r)
      fun a q haq V i z ↦ h U V i t r a q haq x y z

section Morphism

variable
  (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The morphism `Tot(K ⊗ SheafHom(M, L)) ⟶ SheafHom(M, Tot(K ⊗ L))`: the diagonal morphism
`K ⟶ SheafHom(L, Tot(K ⊗ L))` followed by the composition. -/
def tensorHomInterchange :
    tensorTotal X K (sheafHomComplex X M L).obj ⟶
      (sheafHomComplex X M (tensorTotal X K L)).obj :=
  tensorTotalMap X (diagonalMap X K L) (𝟙 (sheafHomComplex X M L).obj) ≫
    compositionMap X M L (tensorTotal X K L)

/-- The morphism takes `x ⊗ φ` to `m ↦ x|_V ⊗ φ(m)`, for sections `m` over `V ⟶ U`. -/
lemma tensorHomInterchange_applyHomSectionOver (U V : X.C) (i : V ⟶ U) (p q a s b : ℤ)
    (has : a + q = s) (hsb : s + p = b) (x : (K.X p).val.obj (op U))
    (φ : ((sheafHomComplex X M L).obj.X q).val.obj (op U)) (m : (M.X a).val.obj (op V)) :
    applyHomSectionOver X (sheafHomComplex X M (tensorTotal X K L)) U V i (p + q) a b
        (by lia)
        (((tensorHomInterchange X K L M).f (p + q)).val.app (op U)
          (tensorTotalSection X K (sheafHomComplex X M L).obj U p q x φ)) m =
      tensorTotalSectionAt X K L V p s b (by lia) (restrictSection X i x)
        (applyHomSectionOver X (sheafHomComplex X M L) U V i q a s has φ m) := by
  rw [tensorHomInterchange, HomologicalComplex.comp_f,
    comp_val_app_apply, tensorTotalMap_tensorTotalSection, HomologicalComplex.id_f,
    SheafOfModules.id_val, PresheafOfModules.id_app, compositionMap_tensorTotalSection,
    compositionSection_applyOver X U V i p q (p + q) a s b rfl has hsb,
    diagonalMap_apply, diagonalHomSection_applyOver]
  rfl

/-- The morphism takes `x ⊗ φ` to `m ↦ x ⊗ φ(m)`. -/
lemma tensorHomInterchange_applyHomSection (U : X.C) (p q a s b : ℤ) (has : a + q = s)
    (hsb : s + p = b) (x : (K.X p).val.obj (op U))
    (φ : ((sheafHomComplex X M L).obj.X q).val.obj (op U)) (m : (M.X a).val.obj (op U)) :
    applyHomSection X (sheafHomComplex X M (tensorTotal X K L)) U (p + q) a b (by lia)
        (((tensorHomInterchange X K L M).f (p + q)).val.app (op U)
          (tensorTotalSection X K (sheafHomComplex X M L).obj U p q x φ)) m =
      tensorTotalSectionAt X K L U p s b (by lia) x
        (applyHomSection X (sheafHomComplex X M L) U q a s has φ m) := by
  rw [applyHomSection, tensorHomInterchange_applyHomSectionOver X K L M U U (𝟙 U) p q a s b has
    hsb x φ m, restrictSection_id]

end Morphism

section Natural

variable {K K' L L' M M' :
  CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The morphism `Tot(K ⊗ SheafHom(M, L)) ⟶ SheafHom(M, Tot(K ⊗ L))` is natural in `K`, `L` and `M`.
-/
@[stacks 0BYT "functoriality in all three complexes"]
theorem tensorHomInterchange_natural (f : K ⟶ K') (g : L ⟶ L') (h : M' ⟶ M) :
    tensorHomInterchange X K L M ≫ homMap X h (tensorTotalMap X f g) =
      tensorTotalMap X f (homMap X h g) ≫ tensorHomInterchange X K' L' M' := by
  refine tensorTotalHomSection_ext X fun U V i p q a b hab x φ m ↦ ?_
  rw [HomologicalComplex.comp_f, comp_val_app_apply,
    applyHomSectionOver_homMap X h (tensorTotalMap X f g) U V i (p + q) a b hab _ m,
    tensorHomInterchange_applyHomSectionOver X K L M U V i p q a (a + q) b rfl (by lia)
      x φ _,
    tensorTotalMap_tensorTotalSectionAt, HomologicalComplex.comp_f, comp_val_app_apply,
    tensorTotalMap_tensorTotalSection,
    tensorHomInterchange_applyHomSectionOver X K' L' M' U V i p q a (a + q) b rfl (by lia)
      ((f.f p).val.app (op U) x) _ m,
    applyHomSectionOver_homMap X h g U V i q a (a + q) rfl φ m,
    restrictSection_natural X (f.f p) i x]

/-- The interchange morphism is natural in `K`. -/
theorem tensorHomInterchange_natural_tensor (f : K ⟶ K')
    (L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    tensorHomInterchange X K L M ≫ homMap X (𝟙 M) (tensorTotalMap X f (𝟙 L)) =
      tensorTotalMap X f (𝟙 (sheafHomComplex X M L).obj) ≫ tensorHomInterchange X K' L M := by
  have hn := tensorHomInterchange_natural X f (𝟙 L) (𝟙 M)
  rwa [homMap_id] at hn

/-- The interchange morphism is natural in `M`. -/
theorem tensorHomInterchange_natural_source
    (K L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (h : M' ⟶ M) :
    tensorHomInterchange X K L M ≫ homMap X h (𝟙 (tensorTotal X K L)) =
      tensorTotalMap X (𝟙 K) (homMap X h (𝟙 L)) ≫ tensorHomInterchange X K L M' := by
  have hn := tensorHomInterchange_natural X (𝟙 K) (𝟙 L) h
  rwa [tensorTotalMap_id] at hn

end Natural

end AlgebraicGeometry.RingedSite

end
