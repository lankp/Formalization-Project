/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/SkyscraperUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.DerivedTensorResidueFieldSkyscraper
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkPseudoCoherent
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import Preliminaries.SheavesOfModules.StalkSkyscraperAdjunction
public import SchemeTheory.PropertiesOfSchemes.StalkRingComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# A complex supported at a closed point is the derived skyscraper of its stalk

Let `X` be a scheme and `x` a closed point. The stalk functor at `x` is left adjoint to the
skyscraper functor at `x`, both exact, so the adjunction descends to the derived categories:
`(-)_x ⊣ i_{x,*}` on `D(𝒪_X)` and `D(𝒪_{X,x})`. If `M ∈ D(𝒪_X)` has zero derived stalk at every
point other than `x`, the unit `M ⟶ i_{x,*}(M_x)` is an isomorphism: it is so on stalks at `x`
because the counit `(i_{x,*}N)_x ⟶ N` is an isomorphism, and at every other point both sides
vanish, the skyscraper at a closed point having zero stalk away from it.

## Main results

* `DCAG.AlgebraicGeometry.DerivedVarieties.Orlov.isZero_stalkFunctor_skyscraperObj_of_ne`: the
  skyscraper at a closed point has zero stalk away from it.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

attribute [local instance 100000] HasDerivedCategory.standard

variable (X : Scheme.{u}) (x : X)

/-- **The skyscraper at a closed point has zero stalk away from it.** Over an open missing `x`
the sections of the skyscraper are functions on the empty type `PLift (x ∈ U)`. -/
theorem isZero_stalkFunctor_skyscraperObj_of_ne (hx : IsClosed ({x} : Set X)) {y : X}
    (hy : y ≠ x)
    (N : ModuleCat.{u} (ToType (DCAG.StalkRingComparison.stalkRing X x))) :
    IsZero ((SheafOfModules.stalkFunctor X.ringCatSheaf y).obj
      (SheafOfModules.skyscraperObj X.ringCatSheaf x N)) := by
  rw [SheafOfModules.isZero_stalkFunctor_obj_iff, AddCommGrpCat.isZero_iff_subsingleton]
  refine ⟨fun a b => ?_⟩
  suffices ∀ t : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
      (SheafOfModules.skyscraperObj X.ringCatSheaf x N).val.presheaf y, t = 0 by
    rw [this a, this b]
  intro t
  obtain ⟨U, hyU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (SheafOfModules.skyscraperObj X.ringCatSheaf x N).val.presheaf (x := y) t
  let V : Opens X := ⟨{x}ᶜ, hx.isOpen_compl⟩
  have hyW : y ∈ U ⊓ V := ⟨hyU, hy⟩
  rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (inf_le_left : U ⊓ V ≤ U)) y hyW s]
  have hsub : Subsingleton
      ((SheafOfModules.skyscraperObj X.ringCatSheaf x N).val.presheaf.obj (op (U ⊓ V))) :=
    ⟨fun f g => funext fun h => (h.down.2 rfl).elim⟩
  rw [Subsingleton.elim ((SheafOfModules.skyscraperObj X.ringCatSheaf x N).val.presheaf.map
    (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s) 0, map_zero]

/-- The counit `(i_{x,*}N)_x ⟶ N` of the stalk-skyscraper adjunction is an isomorphism. -/
theorem isIso_stalkSkyscraperAdjunction_counit :
    IsIso (SheafOfModules.stalkSkyscraperAdjunction X.ringCatSheaf x).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro N
  change IsIso (SheafOfModules.stalkSkyscraperDown X.ringCatSheaf x _ N (𝟙 _))
  unfold SheafOfModules.stalkSkyscraperDown
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _)
    (SheafOfModules.skyscraperStalkIsoObj X.ringCatSheaf x N).isIso_hom

end DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

end
