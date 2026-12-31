/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InternalHomSiteVariance/FirstVariable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomVariance
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomVariance
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforward
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# The internal Hom takes colimits in the first variable to limits

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 03EN](https://stacks.math.columbia.edu/tag/03EN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.SheafOfModules.InternalHom

section Sheaf

universe v u w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable (O : Sheaf J CommRingCat.{w})

/-- The internal Hom of two sheaves of modules. -/
@[sga "4 IV 12.1" "partial"]
noncomputable def sheafInternalHomObj
    (F G : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf O)) :
    _root_.SheafOfModules.{max u v} (Tensor.ringSheaf O) :=
  ⟨internalHom O.obj F.val G.val, internalHom_isSheaf O.obj F.val G.val G.isSheaf⟩

/-- The morphism `Hom(F', G) ⟶ Hom(F, G)` of `f : F ⟶ F'`. -/
noncomputable def sheafInternalHomObjMapLeft
    {F F' G : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf O)} (f : F ⟶ F') :
    sheafInternalHomObj J O F' G ⟶ sheafInternalHomObj J O F G :=
  ⟨DCAG.PresheafOfModules.InternalHom.internalHomMapLeft O.obj f.val⟩

/-- The functor `F ↦ Hom(F, G)` to the opposite category. -/
@[sga "4 IV 12.2" "partial"]
noncomputable def sheafInternalHomFunctor
    (G : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf O)) :
    _root_.SheafOfModules.{max u v} (Tensor.ringSheaf O) ⥤
      (_root_.SheafOfModules.{max u v} (Tensor.ringSheaf O))ᵒᵖ where
  obj F := op (sheafInternalHomObj J O F G)
  map f := (sheafInternalHomObjMapLeft J O f).op
  map_id _ := Quiver.Hom.unop_inj (by ext; rfl)
  map_comp _ _ := Quiver.Hom.unop_inj (by ext; rfl)

private noncomputable def sheafTranspose
    {A B G : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf O)}
    (f : A ⟶ sheafInternalHomObj J O B G) : B ⟶ sheafInternalHomObj J O A G :=
  ⟨DCAG.PresheafOfModules.InternalHom.transposeHom O.obj f.val⟩

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
private lemma sheafTranspose_involutive
    {A B G : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf O)}
    (f : A ⟶ sheafInternalHomObj J O B G) :
    sheafTranspose J O (sheafTranspose J O f) = f :=
  _root_.SheafOfModules.hom_ext
    (DCAG.PresheafOfModules.InternalHom.transposeHom_involutive O.obj f.val)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] in
private lemma sheafTranspose_comp
    {A A' B G : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf O)}
    (f : A' ⟶ A) (g : A ⟶ sheafInternalHomObj J O B G) :
    sheafTranspose J O (f ≫ g) =
      sheafTranspose J O g ≫ sheafInternalHomObjMapLeft J O f := by
  ext; rfl

/-- The functor `Hom(-, G)` is left adjoint to its opposite. -/
private noncomputable def sheafInternalHomFirstAdjunction
    (G : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf O)) :
    sheafInternalHomFunctor J O G ⊣ (sheafInternalHomFunctor J O G).leftOp :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ sheafTranspose J O f.unop
          invFun := fun f ↦ (sheafTranspose J O f).op
          left_inv := fun f ↦ Quiver.Hom.unop_inj (sheafTranspose_involutive J O f.unop)
          right_inv := sheafTranspose_involutive J O }
      homEquiv_naturality_left_symm := fun f g ↦
        Quiver.Hom.unop_inj (sheafTranspose_comp J O f g)
      homEquiv_naturality_right := fun f g ↦ sheafTranspose_comp J O g.unop f.unop }

/-- The functor `F ↦ Hom(F, G)` takes colimits to limits. -/
@[stacks 03EN "sheaf_first_variable", sga "4 IV 12.2" "partial, special case"]
noncomputable instance sheafInternalHomFunctor_preservesColimitsOfShape
    (G : _root_.SheafOfModules.{max u v} (Tensor.ringSheaf O))
    (I : Type*) [Category I] :
    PreservesColimitsOfShape I (sheafInternalHomFunctor J O G) := by
  have := (sheafInternalHomFirstAdjunction J O G).leftAdjoint_preservesColimits
  infer_instance

end Sheaf

end DCAG.SheafOfModules.InternalHom
