/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/SkyscraperUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoherentModuleStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.DerivedTensorResidueFieldSkyscraper
public import Preliminaries.Injectives.DerivedCategory.DerivedLimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalSurjectivity
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen

/-!
# Stalks of skyscraper modules

Let `x` be a closed point of a scheme `X` and `N` a module over `𝒪_{X,x}`.  The skyscraper module of
`N` has stalk zero at the other points, and its stalk at `x` is `N`.

## Main results

* `isZero_stalkFunctor_skyscraperObj_of_ne`, `isIso_stalkSkyscraperAdjunction_counit`: these
  statements. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

attribute [local instance 100000] HasDerivedCategory.standard

variable (X : Scheme.{u}) (x : X)

/-- The stalk of a skyscraper module at a closed point `x` is zero at every point `y ≠ x`. -/
theorem isZero_stalkFunctor_skyscraperObj_of_ne (hx : IsClosed ({x} : Set X)) {y : X}
    (hy : y ≠ x)
    (N : ModuleCat.{u} (ToType (DCAG.StalkRingComparison.stalkRing X x))) :
    IsZero ((SheafOfModules.stalkFunctor X.ringCatSheaf y).obj
      (SheafOfModules.skyscraperObj X.ringCatSheaf x N)) := by
  rw [SheafOfModules.isZero_stalkFunctor_obj_iff, AddCommGrpCat.isZero_iff_subsingleton]
  refine ⟨fun a b ↦ ?_⟩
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
    ⟨fun f g ↦ funext fun h ↦ (h.down.2 rfl).elim⟩
  rw [Subsingleton.elim ((SheafOfModules.skyscraperObj X.ringCatSheaf x N).val.presheaf.map
    (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s) 0, map_zero]

/-- The counit `(i_{x,*} N)_x ⟶ N` is an isomorphism. -/
theorem isIso_stalkSkyscraperAdjunction_counit :
    IsIso (SheafOfModules.stalkSkyscraperAdjunction X.ringCatSheaf x).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro N
  change IsIso (SheafOfModules.stalkSkyscraperDown X.ringCatSheaf x _ N (𝟙 _))
  unfold SheafOfModules.stalkSkyscraperDown
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _)
    (SheafOfModules.skyscraperStalkIsoObj X.ringCatSheaf x N).isIso_hom

end DCAG.AlgebraicGeometry.DerivedVarieties.Orlov
