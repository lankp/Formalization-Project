/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HypercohomologyEdge/HomologyComparisonCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite

/-!
# When the comparison of cohomology for a left exact functor is an isomorphism

Let `F : A ⥤ B` be a left exact additive functor of abelian categories and `K` a complex over `A`.
The comparison `H^q(F K) ⟶ F(H^q K)` is an isomorphism if and only if the sequence
`F(K^{q-1}) ⟶ F(Z^q K) ⟶ F(H^q K) ⟶ 0` is exact. If `K` is K-injective, then it is an isomorphism as
soon as the comparison `H^q(RF K) ⟶ F(H^q K)` is one.

## Main definitions

* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.cyclesHomologyShortComplex`: the short
  complex `F(K^{q-1}) ⟶ F(Z^q K) ⟶ F(H^q K)`.

## Main results

* `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.isIso_homologyComparison_iff`: the
  criterion.
* `HomologyComparison.isIso_homologyComparison_of_isIso_derivedHomologyComparison_app`:
  the statement on K-injective complexes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe vA uA vB uB

namespace DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

variable {A : Type uA} [Category.{vA} A] [Abelian A]
  {B : Type uB} [Category.{vB} B] [Abelian B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]

section Complexes

/-- The short complex `F(K^{q-1}) ⟶ F(Z^q K) ⟶ F(H^q K)`. -/
def cyclesHomologyShortComplex (K : CochainComplex A ℤ) (q : ℤ) : ShortComplex B :=
  ShortComplex.mk (F.map (K.toCycles (q - 1) q)) (F.map (K.homologyπ q))
    (by rw [← F.map_comp, K.toCycles_comp_homologyπ, F.map_zero])

/-- The short complex `F(K^{q-1}) ⟶ Z^q(F K) ⟶ H^q(F K)`. -/
abbrev cyclesHomologyShortComplexOfMap (K : CochainComplex A ℤ) (q : ℤ) : ShortComplex B :=
  ShortComplex.mk (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).toCycles (q - 1) q)
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ q)
    (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).toCycles_comp_homologyπ (q - 1) q)

/-- The morphism from `F(K^{q-1}) ⟶ Z^q(F K) ⟶ H^q(F K)` to `F(K^{q-1}) ⟶ F(Z^q K) ⟶ F(H^q K)` that
the comparisons of cycles and of cohomology form. -/
def cyclesHomologyShortComplexHom (K : CochainComplex A ℤ) (q : ℤ) :
    cyclesHomologyShortComplexOfMap F K q ⟶ cyclesHomologyShortComplex F K q where
  τ₁ := 𝟙 (F.obj (K.X (q - 1)))
  τ₂ := cyclesComparison F K q
  τ₃ := homologyComparison F K q
  comm₁₂ := (Category.id_comp _).trans (toCycles_comp_cyclesComparison F K q).symm
  comm₂₃ := (homologyπ_comp_homologyComparison F K q).symm

omit [PreservesFiniteLimits F] in
/-- The sequence `F(K^{q-1}) ⟶ Z^q(F K) ⟶ H^q(F K) ⟶ 0` is exact. -/
lemma exact_and_epi_cyclesHomologyShortComplexOfMap (K : CochainComplex A ℤ) (q : ℤ) :
    (cyclesHomologyShortComplexOfMap F K q).Exact ∧
      Epi (cyclesHomologyShortComplexOfMap F K q).g :=
  (ShortComplex.exact_and_epi_g_iff_g_is_cokernel _).2
    ⟨((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyIsCokernel (q - 1) q
      (by simp)⟩

/-- If the comparison `H^q(F K) ⟶ F(H^q K)` is an isomorphism, then the sequence
`F(K^{q-1}) ⟶ F(Z^q K) ⟶ F(H^q K) ⟶ 0` is exact. -/
lemma exact_and_epi_of_isIso_homologyComparison (K : CochainComplex A ℤ) (q : ℤ)
    [IsIso (homologyComparison F K q)] :
    (cyclesHomologyShortComplex F K q).Exact ∧ Epi (cyclesHomologyShortComplex F K q).g := by
  have : IsIso (cyclesHomologyShortComplexHom F K q) := by
    rw [ShortComplex.isIso_iff]
    exact ⟨inferInstanceAs (IsIso (𝟙 _)), isIso_cyclesComparison F K q,
      inferInstanceAs (IsIso (homologyComparison F K q))⟩
  exact (ShortComplex.exact_and_epi_g_iff_of_iso
    (asIso (cyclesHomologyShortComplexHom F K q))).1
      (exact_and_epi_cyclesHomologyShortComplexOfMap F K q)

/-- If the sequence `F(K^{q-1}) ⟶ F(Z^q K) ⟶ F(H^q K) ⟶ 0` is exact, then the comparison
`H^q(F K) ⟶ F(H^q K)` is an isomorphism. -/
lemma isIso_homologyComparison_of_exact_of_epi (K : CochainComplex A ℤ) (q : ℤ)
    (hex : (cyclesHomologyShortComplex F K q).Exact)
    (hepi : Epi (cyclesHomologyShortComplex F K q).g) :
    IsIso (homologyComparison F K q) := by
  obtain ⟨c, hc₁, hc₂⟩ := (isIso_cyclesComparison F K q).out
  let X := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have hT := hex.gIsCokernel
  have hw : F.map (K.toCycles (q - 1) q) ≫ c ≫ X.homologyπ q = 0 := by
    rw [← toCycles_comp_cyclesComparison_assoc, reassoc_of% hc₁]
    exact X.toCycles_comp_homologyπ (q - 1) q
  let j : F.obj (K.homology q) ⟶ X.homology q :=
    hT.desc (CokernelCofork.ofπ (c ≫ X.homologyπ q) hw)
  have hj : F.map (K.homologyπ q) ≫ j = c ≫ X.homologyπ q :=
    hT.fac (CokernelCofork.ofπ _ hw) WalkingParallelPair.one
  refine ⟨j, ?_, ?_⟩
  · apply (cancel_epi (X.homologyπ q)).1
    rw [homologyπ_comp_homologyComparison_assoc, hj, reassoc_of% hc₁, Category.comp_id]
  · have : Epi (F.map (K.homologyπ q)) := hepi
    apply (cancel_epi (F.map (K.homologyπ q))).1
    rw [reassoc_of% hj, homologyπ_comp_homologyComparison, reassoc_of% hc₂, Category.comp_id]

/-- The comparison `H^q(F K) ⟶ F(H^q K)` is an isomorphism if and only if the sequence
`F(K^{q-1}) ⟶ F(Z^q K) ⟶ F(H^q K) ⟶ 0` is exact. -/
theorem isIso_homologyComparison_iff (K : CochainComplex A ℤ) (q : ℤ) :
    IsIso (homologyComparison F K q) ↔
      (cyclesHomologyShortComplex F K q).Exact ∧ Epi (cyclesHomologyShortComplex F K q).g :=
  ⟨fun _ ↦ exact_and_epi_of_isIso_homologyComparison F K q,
    fun h ↦ isIso_homologyComparison_of_exact_of_epi F K q h.1 h.2⟩

end Complexes

section Derived

variable [HasDerivedCategory A] [HasDerivedCategory B]

/-- If `homotopyHomologyComparisonToDerived` is an isomorphism at a complex `K`, then so is the
comparison `H^q(F K) ⟶ F(H^q K)`. -/
lemma isIso_homologyComparison_of_isIso_homotopyHomologyComparisonToDerived_app
    (K : CochainComplex A ℤ) (q : ℤ)
    (h : IsIso ((homotopyHomologyComparisonToDerived F q).app
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K))) :
    IsIso (homologyComparison F K q) := by
  rw [homotopyHomologyComparisonToDerived, homologyComparisonOnHomotopy] at h
  simp only [NatTrans.comp_app, Localization.liftNatTrans_app, isIso_comp_left_iff,
    isIso_comp_right_iff] at h
  exact h

/-- If the comparison `H^q(RF I) ⟶ F(H^q I)` is an isomorphism for a K-injective complex `I`, then
so is `H^q(F I) ⟶ F(H^q I)`. -/
lemma isIso_homologyComparison_of_isIso_derivedHomologyComparison_app
    (R : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) (q : ℤ)
    (I : CochainComplex A ℤ) (hI : I.IsKInjective)
    (h : IsIso ((derivedHomologyComparison F R α hA q).app
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))) :
    IsIso (homologyComparison F I q) := by
  have hα : IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
      (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hA).2
      (D := DerivedCategory A) (L := DerivedCategory.Qh) R α I hI
  refine isIso_homologyComparison_of_isIso_homotopyHomologyComparisonToDerived_app F I q ?_
  rw [← derivedHomologyComparison_fac_app F R α hA q]
  infer_instance

end Derived

end DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

end
