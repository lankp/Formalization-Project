/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SheafTensorUnitIsoLeftMaps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorOfStrictlyPerfectComplexes
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorUnitIsoLeftNaturality
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Endomorphisms of the structure sheaf and the unit isomorphism
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

namespace DCAG.SheafOfModules.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

section LeftUnitor

/-- The left unitor of presheaves, followed by the counit of the sheafification, is natural. -/
private lemma sheafify_leftUnitor_counit_naturality {M M' : SheafOfModules.{w} (ringSheaf R)}
    (f : M ⟶ M') :
    (sheafification R).map (𝟙_ (PresheafOfModules (ringSheaf R).obj) ◁ f.val) ≫
        (sheafification R).map (λ_ M'.val).hom ≫ (sheafificationForgetAdjunction R).counit.app M' =
      ((sheafification R).map (λ_ M.val).hom ≫ (sheafificationForgetAdjunction R).counit.app M) ≫
        f :=
  calc _ = (sheafification R).map ((λ_ M.val).hom ≫ f.val) ≫
        (sheafificationForgetAdjunction R).counit.app M' := by
          rw [← MonoidalCategory.leftUnitor_naturality]; exact (Functor.map_comp_assoc _ _ _ _).symm
    _ = (sheafification R).map (λ_ M.val).hom ≫ (sheafification R).map f.val ≫
        (sheafificationForgetAdjunction R).counit.app M' := Functor.map_comp_assoc _ _ _ _
    _ = _ := (congrArg _ ((sheafificationForgetAdjunction R).counit.naturality f)).trans
        (Category.assoc _ _ _).symm

/-- The two isomorphisms `O ⊗ O ≅ O` agree. -/
theorem sheafTensorUnitIsoLeft_unit :
    sheafTensorUnitIsoLeft R (SheafOfModules.unit (ringSheaf R)) =
      sheafTensorUnitIsoRight R (SheafOfModules.unit (ringSheaf R)) := by
  have h : (λ_ (SheafOfModules.unit (ringSheaf R)).val).hom =
      (ρ_ (SheafOfModules.unit (ringSheaf R)).val).hom :=
    MonoidalCategory.unitors_equal
  exact Iso.ext (congrArg (fun φ ↦ (sheafification R).map φ ≫
    (sheafificationForgetAdjunction R).counit.app (SheafOfModules.unit (ringSheaf R))) h)

/-- For an endomorphism `e` of `O`, the isomorphism `O ⊗ O ≅ O` takes `e ⊗ 1` to `e`. -/
theorem sheafTensorMap_app_unit_comp_sheafTensorUnitIsoLeft
    (e : SheafOfModules.unit (ringSheaf R) ⟶ SheafOfModules.unit (ringSheaf R)) :
    ((sheafTensor R).map e).app (SheafOfModules.unit (ringSheaf R)) ≫
        (sheafTensorUnitIsoLeft R (SheafOfModules.unit (ringSheaf R))).hom =
      (sheafTensorUnitIsoLeft R (SheafOfModules.unit (ringSheaf R))).hom ≫ e := by
  rw [sheafTensorUnitIsoLeft_unit]
  exact sheafTensorUnitIsoRight_naturality R e

/-- Let `u : X ≅ O` and `f : X ⟶ X`. The isomorphism `X ⊗ X ≅ O ⊗ X ≅ X` takes `f ⊗ 1` to `f`. -/
theorem sheafTensorMap_app_comp_sheafTensorUnitIsoLeft_of_iso
    {X : SheafOfModules.{w} (ringSheaf R)} (u : X ≅ SheafOfModules.unit (ringSheaf R))
    (f : X ⟶ X) :
    ((sheafTensor R).map f).app X ≫ ((sheafTensor R).map u.hom).app X ≫
        (sheafTensorUnitIsoLeft R X).hom =
      ((sheafTensor R).map u.hom).app X ≫ (sheafTensorUnitIsoLeft R X).hom ≫ f := by
  set e := u.inv ≫ f ≫ u.hom with he
  have heu : f ≫ u.hom = u.hom ≫ e := by simp [he]
  have h1 : ((sheafTensor R).map f).app X ≫ ((sheafTensor R).map u.hom).app X =
      ((sheafTensor R).map u.hom).app X ≫ ((sheafTensor R).map e).app X := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, heu]
  have hlu : ((sheafTensor R).obj (SheafOfModules.unit (ringSheaf R))).map u.hom ≫
      (sheafTensorUnitIsoLeft R _).hom = (sheafTensorUnitIsoLeft R X).hom ≫ u.hom :=
    sheafify_leftUnitor_counit_naturality R u.hom
  have h2 : ((sheafTensor R).map e).app X ≫ (sheafTensorUnitIsoLeft R X).hom =
      (sheafTensorUnitIsoLeft R X).hom ≫ f := by
    rw [← cancel_mono u.hom, Category.assoc, Category.assoc, heu, ← hlu, ← Category.assoc,
      ← ((sheafTensor R).map e).naturality u.hom, Category.assoc,
      sheafTensorMap_app_unit_comp_sheafTensorUnitIsoLeft, ← Category.assoc, hlu, Category.assoc]
  rw [← Category.assoc, h1, Category.assoc, h2]

end LeftUnitor

end DCAG.SheafOfModules.Tensor
