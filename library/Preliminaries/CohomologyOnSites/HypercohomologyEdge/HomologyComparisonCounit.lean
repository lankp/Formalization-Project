/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/HomologyComparisonCounit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.HomologyComparisonCriteria
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints

/-!
# The counit of an adjunction on complexes, in cohomology

Let `G₀ ⊣ H₀` be an adjunction of additive functors of abelian categories, with `G₀` exact, and let
`K` be a complex. In cohomology the counit `G₀(H₀ K) ⟶ K` is the composite
`H^q(G₀ H₀ K) ≅ G₀(H^q(H₀ K)) ⟶ G₀ H₀ (H^q K) ⟶ H^q K` of the comparisons for `G₀` and `H₀` with the
counit at `H^q K`.

## Main results

* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.isIso_homologyComparison_of_exact`: for an
  exact functor `F` the comparison `H^q(F K) ⟶ F(H^q K)` is an isomorphism.
* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.homologyMap_counit_eq`: the description of
  the counit in cohomology.
* `HomologyComparison.isIso_homologyMap_counit_of_isIso_homologyComparison`:
  if the comparison for `H₀` and the counit at `H^q K` are isomorphisms, then so is the counit at
  `K` in degree `q`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

section Exact

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- For an exact functor `F` the comparison `H^q(F K) ⟶ F(H^q K)` is an isomorphism. -/
theorem isIso_homologyComparison_of_exact (K : CochainComplex A ℤ) (q : ℤ) :
    IsIso (homologyComparison F K q) := by
  obtain ⟨hex, -⟩ := (ShortComplex.exact_and_epi_g_iff_g_is_cokernel
    (ShortComplex.mk (K.toCycles (q - 1) q) (K.homologyπ q)
      (K.toCycles_comp_homologyπ (q - 1) q))).2 ⟨K.homologyIsCokernel (q - 1) q (by simp)⟩
  exact isIso_homologyComparison_of_exact_of_epi F K q (hex.map F)
    (inferInstance : Epi (F.map (K.homologyπ q)))

end Exact

variable {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
  {G₀ : B ⥤ A} {H₀ : A ⥤ B} [G₀.Additive] [PreservesFiniteLimits G₀]
  [PreservesFiniteColimits G₀] [H₀.Additive] [PreservesFiniteLimits H₀] (adj : G₀ ⊣ H₀)

omit [PreservesFiniteColimits G₀] in
/-- A morphism of complexes `G₀(H₀ K) ⟶ K` that is the counit in every degree is, on cycles, the
composite of the comparisons for `G₀` and `H₀` with the counit at `Z^q K`. -/
lemma cyclesMap_eq_of_f_eq_counit (K : CochainComplex A ℤ)
    (c : (G₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((H₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶ K)
    (hc : ∀ n, c.f n = adj.counit.app (K.X n)) (q : ℤ) :
    HomologicalComplex.cyclesMap c q =
      cyclesComparison G₀ ((H₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) q ≫
        G₀.map (cyclesComparison H₀ K q) ≫ adj.counit.app (K.cycles q) := by
  apply (cancel_mono (K.iCycles q)).1
  rw [HomologicalComplex.cyclesMap_i, hc, Category.assoc, Category.assoc,
    ← adj.counit_naturality, ← G₀.map_comp_assoc,
    cyclesComparison_comp_map_iCycles, cyclesComparison_comp_map_iCycles_assoc]

omit [PreservesFiniteColimits G₀] in
/-- A morphism of complexes `G₀(H₀ K) ⟶ K` that is the counit in every degree is, in cohomology, the
composite of the comparisons for `G₀` and `H₀` with the counit at `H^q K`. -/
theorem homologyMap_eq_of_f_eq_counit (K : CochainComplex A ℤ)
    (c : (G₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((H₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶ K)
    (hc : ∀ n, c.f n = adj.counit.app (K.X n)) (q : ℤ) :
    HomologicalComplex.homologyMap c q =
      homologyComparison G₀ ((H₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) q ≫
        G₀.map (homologyComparison H₀ K q) ≫ adj.counit.app (K.homology q) := by
  apply (cancel_epi (HomologicalComplex.homologyπ _ q)).1
  rw [HomologicalComplex.homologyπ_naturality, cyclesMap_eq_of_f_eq_counit adj K c hc,
    homologyπ_comp_homologyComparison_assoc, ← G₀.map_comp_assoc,
    homologyπ_comp_homologyComparison, G₀.map_comp, Category.assoc, Category.assoc,
    Category.assoc]
  congr 2
  exact (adj.counit.naturality (K.homologyπ q)).symm

omit [PreservesFiniteColimits G₀] in
/-- The counit of the adjunction on complexes is, in cohomology, the composite of the comparisons
for `G₀` and `H₀` with the counit at `H^q K`. -/
theorem homologyMap_counit_eq (K : CochainComplex A ℤ) (q : ℤ) :
    HomologicalComplex.homologyMap
        ((Adjunction.mapHomologicalComplexAdjunction adj (ComplexShape.up ℤ)).counit.app K) q =
      homologyComparison G₀ ((H₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) q ≫
        G₀.map (homologyComparison H₀ K q) ≫ adj.counit.app (K.homology q) :=
  homologyMap_eq_of_f_eq_counit adj K _ (fun _ ↦ rfl) q

/-- If the comparison `H^q(H₀ K) ⟶ H₀(H^q K)` and the counit at `H^q K` are isomorphisms, then the
counit of the adjunction on complexes at `K` is an isomorphism in degree `q`. -/
theorem isIso_homologyMap_counit_of_isIso_homologyComparison (K : CochainComplex A ℤ) (q : ℤ)
    (h₁ : IsIso (homologyComparison H₀ K q)) (h₂ : IsIso (adj.counit.app (K.homology q))) :
    IsIso (HomologicalComplex.homologyMap
      ((Adjunction.mapHomologicalComplexAdjunction adj (ComplexShape.up ℤ)).counit.app K) q) := by
  have := isIso_homologyComparison_of_exact G₀
    ((H₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) q
  rw [homologyMap_counit_eq]
  infer_instance

end DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

end
