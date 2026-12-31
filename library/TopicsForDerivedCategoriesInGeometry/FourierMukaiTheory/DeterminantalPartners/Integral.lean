/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.DeterminantalPartners.CubicCharts
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.DeterminantalPartners.UniversalSolutions
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Defs
import Preliminaries.CommutativeAlgebra.MvPolynomial.MinimalPrimeVariables
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.BundleChartPoint
import SchemeTheory.MorphismsOfSchemes.CompleteIntersection.IntegralOfCharts

/-!
# The two surfaces are integral local complete intersections

Over $x_3 \ne 0$ each of the two surfaces is covered by two charts, which are given by `c` equations
in an affine space of dimension `c + 2` and have no irreducible component over the point
$o = (0 : 0 : 0 : 1)$. Since the surfaces are regular and irreducible over the complement of $o$,
they are integral of dimension two and local complete intersections.

## Main results

* `DCAG.DeterminantalPartners.isIntegral_first`,
  `DCAG.DeterminantalPartners.isIntegral_second`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TopologicalSpace
open DCAG.RelativeProj

universe u

namespace DCAG.DeterminantalPartners

variable {k : Type u} [Field k] {N E Q : (projectiveThreeSpace (Spec (.of k))).Modules}
  [Q.IsQuasicoherent] {σ : N ⟶ E}

/-- A chart over $x_3 \ne 0$ which is given by `c` equations in an affine space has no irreducible
component over the point $o$, if more than `c` of the variables are among the first three
coordinates. -/
theorem exists_isOpenImmersion_bundleChart_of_isUniversalSolution
    {A : Matrix (Fin 2) (Fin 2) (MvPolynomial CoordinateIndex.{u} ℤ)}
    (hA : HasCoordinateMatrix σ A) (v : E ⟶ Q) [Epi v] (w : σ ≫ v = 0)
    (hv : IsColimit (CokernelCofork.ofπ v w)) {i : Fin 2} {n c : ℕ}
    (f : Fin c → MvPolynomial (Fin n) k) {I : Ideal (MvPolynomial (Fin n) k)}
    (hI : I = Ideal.span (Set.range f)) {s : k →+* MvPolynomial (Fin n) k ⧸ I}
    {px : CoordinateIndex.{u} → MvPolynomial (Fin n) k} {l : Fin 2 → MvPolynomial (Fin n) k ⧸ I}
    (h : IsUniversalSolution A (⟨3⟩ : CoordinateIndex.{u}) i s
      (fun n ↦ Ideal.Quotient.mk I (px n)) l)
    (t : Finset (Fin n)) (ht : c < t.card) (hpx : ∀ a ∈ t, ∃ r : Fin 3, px ⟨r.castSucc⟩ = X a) :
    ∃ m : Spec (.of (MvPolynomial (Fin n) k ⧸ I)) ⟶ projectiveBundle _ Q, IsOpenImmersion m ∧
      Set.range m = bundleChart hA v (⟨3⟩ : CoordinateIndex.{u}) i ∧
      (∀ p : PrimeSpectrum (MvPolynomial (Fin n) k ⧸ I), m (p : Spec (.of _)) ∉ cubicOpen Q →
        ∀ r : Fin 3, Ideal.Quotient.mk I (px ⟨r.castSucc⟩) ∈ p.asIdeal) ∧
      ∀ p : PrimeSpectrum (MvPolynomial (Fin n) k ⧸ I), p.asIdeal ∈ minimalPrimes _ →
        m (p : Spec (.of _)) ∈ cubicOpen Q := by
  subst hI
  obtain ⟨m, hf, hm, hr, -, hc⟩ := exists_spec_isOpenImmersion_bundleChart hA v w hv _ h
  have hmem (p : PrimeSpectrum (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f)))
      (hp : m (p : Spec (.of _)) ∉ cubicOpen Q) (r : Fin 3) :
      Ideal.Quotient.mk _ (px ⟨r.castSucc⟩) ∈ p.asIdeal := by
    by_contra hn
    refine hp (Opens.mem_iSup.2 ⟨r, ?_⟩)
    exact mem_coordinateOpen_of_notMem (m ≫ projectiveBundleToBase _ Q) hf hc p ⟨r.castSucc⟩ hn
  refine ⟨m, hm, hr, hmem, fun p hp ↦ ?_⟩
  by_contra hn
  obtain ⟨a, ha, hap⟩ := exists_X_notMem_of_mem_minimalPrimes f hp t ht
  obtain ⟨r, hra⟩ := hpx a ha
  exact hap (hra ▸ hmem p hn r)

/-- **The surfaces are integral of dimension two and local complete intersections**, if they are the
cubic surface over $\mathbf{P}^3 \setminus \{o\}$ and given over $x_3 \ne 0$ by few equations. -/
theorem IsCubicOverComplement.isIntegral (g : projectiveBundle _ Q ⟶ Spec (.of k))
    [LocallyOfFiniteType g] (hQ : IsCubicOverComplement Q) (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
    {y : projectiveBundle _ Q} (hy : ∀ j, projectiveBundleToBase _ Q y ∈
      coordinateOpen (Spec (.of k)) (j : CoordinateIndex.{u}))
    (h : ∀ y : projectiveBundle _ Q, projectiveBundleToBase _ Q y ∈
        coordinateOpen (Spec (.of k)) (⟨3⟩ : CoordinateIndex.{u}) →
      ∃ (n c : ℕ) (_ : n = c + 2) (f : Fin c → MvPolynomial (Fin n) k)
        (I : Ideal (MvPolynomial (Fin n) k)) (_ : I = Ideal.span (Set.range f))
        (m : Spec (.of (MvPolynomial (Fin n) k ⧸ I)) ⟶ projectiveBundle _ Q), IsOpenImmersion m ∧
          y ∈ Set.range m ∧ ∀ p : PrimeSpectrum (MvPolynomial (Fin n) k ⧸ I),
            p.asIdeal ∈ minimalPrimes _ → m (p : Spec (.of _)) ∈ cubicOpen Q) :
    IsIntegral (projectiveBundle _ Q) ∧ topologicalKrullDim (projectiveBundle _ Q) = 2 ∧
      Scheme.IsLocalCompleteIntersectionOver k g := by
  obtain ⟨m₀, _, hm₀⟩ := hQ 0
  have h0 : m₀.opensRange = projectiveBundleToBase _ Q ⁻¹ᵁ
      coordinateOpen (Spec (.of k)) (⟨Fin.castSucc 0⟩ : CoordinateIndex.{u}) := Opens.ext hm₀
  refine isIntegral_of_charts k (cubicOpen Q) g (hQ.isIrreducible h₂ h₃ hy)
    (hQ.isRegularLocalRing h₂ h₃) (U := m₀.opensRange) ⟨y, h0 ▸ hy _⟩ ?_ fun z ↦ ?_
  · refine (IsHomeomorph.topologicalKrullDim_eq _
      (m₀.isOpenEmbedding.toIsEmbedding.toHomeomorph).isHomeomorph).symm.trans ?_
    exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
      (ringKrullDim_cubicChart h₂ h₃ 0)
  obtain ⟨⟨j⟩, hj⟩ := exists_mem_coordinateOpen (projectiveBundleToBase _ Q z)
  induction j using Fin.lastCases with
  | last => exact h z hj
  | cast r =>
    obtain ⟨m, hm, hmr⟩ := hQ r
    exact ⟨3, 1, rfl, fun _ ↦ cubicChart k r, _, by rw [Set.range_const], m, hm, hmr ▸ hj,
      fun p _ ↦ Opens.mem_iSup.2 ⟨r, hmr.le ⟨p, rfl⟩⟩⟩

variable (v : E ⟶ Q) [Epi v] (w : σ ≫ v = 0) (hv : IsColimit (CokernelCofork.ofπ v w))

section Charts

include w hv

/-- The chart $x_3 = 1$, $l_0 = 1$ of the first surface. -/
theorem exists_isOpenImmersion_regularChart (hA : HasCoordinateMatrix σ partnerMatrix.{u}) :
    ∃ m : Spec (.of (MvPolynomial (Fin 3) k ⧸ Ideal.span {regularChartEquation k})) ⟶
        projectiveBundle _ Q,
      IsOpenImmersion m ∧ Set.range m = bundleChart hA v (⟨3⟩ : CoordinateIndex.{u}) 0 ∧
      (∀ p : PrimeSpectrum (MvPolynomial (Fin 3) k ⧸ Ideal.span {regularChartEquation k}),
        m (p : Spec (.of _)) ∉ cubicOpen Q → ∀ r : Fin 3, Ideal.Quotient.mk _ (coordinateVector.{u}
          ((X 1 ^ 2 + X 2 ^ 2) * X 0) (X 1) (X 2) 1 ⟨r.castSucc⟩) ∈ p.asIdeal) ∧
      ∀ p : PrimeSpectrum (MvPolynomial (Fin 3) k ⧸ Ideal.span {regularChartEquation k}),
        p.asIdeal ∈ minimalPrimes _ → m (p : Spec (.of _)) ∈ cubicOpen Q := by
  refine exists_isOpenImmersion_bundleChart_of_isUniversalSolution hA v w hv
    (fun _ : Fin 1 ↦ regularChartEquation k) (by rw [Set.range_const])
    (isUniversalSolution_regularChart k) {1, 2} (by decide) fun a ha ↦ ?_
  obtain rfl | rfl : a = 1 ∨ a = 2 := by simpa using ha
  exacts [⟨1, rfl⟩, ⟨2, rfl⟩]

/-- The chart $x_3 = 1$, $l_1 = 1$ of the first surface. -/
theorem exists_isOpenImmersion_singularChart (hA : HasCoordinateMatrix σ partnerMatrix.{u}) :
    ∃ m : Spec (.of (MvPolynomial (Fin 4) k ⧸
        Ideal.span (Set.range (singularChartEquation k)))) ⟶ projectiveBundle _ Q,
      IsOpenImmersion m ∧ Set.range m = bundleChart hA v (⟨3⟩ : CoordinateIndex.{u}) 1 ∧
      (∀ p : PrimeSpectrum
          (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range (singularChartEquation k))),
        m (p : Spec (.of _)) ∉ cubicOpen Q → ∀ r : Fin 3, Ideal.Quotient.mk _
          (coordinateVector.{u} (X 0) (X 1) (X 2) 1 ⟨r.castSucc⟩) ∈ p.asIdeal) ∧
      ∀ p : PrimeSpectrum
          (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range (singularChartEquation k))),
        p.asIdeal ∈ minimalPrimes _ → m (p : Spec (.of _)) ∈ cubicOpen Q := by
  refine exists_isOpenImmersion_bundleChart_of_isUniversalSolution hA v w hv
    (singularChartEquation k) rfl (isUniversalSolution_singularChart k) {0, 1, 2} (by decide)
    fun a ha ↦ ?_
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by simpa using ha
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- The chart $x_3 = 1$, $l_0 = 1$ of the second surface. -/
theorem exists_isOpenImmersion_nonNormalChart
    (hA : HasCoordinateMatrix σ partnerMatrix.{u}.transpose) :
    ∃ m : Spec (.of (MvPolynomial (Fin 3) k ⧸ Ideal.span {nonNormalChartEquation k})) ⟶
        projectiveBundle _ Q,
      IsOpenImmersion m ∧ Set.range m = bundleChart hA v (⟨3⟩ : CoordinateIndex.{u}) 0 ∧
      ∀ p : PrimeSpectrum (MvPolynomial (Fin 3) k ⧸ Ideal.span {nonNormalChartEquation k}),
        p.asIdeal ∈ minimalPrimes _ → m (p : Spec (.of _)) ∈ cubicOpen Q := by
  obtain ⟨m, hm, hr, -, h⟩ := exists_isOpenImmersion_bundleChart_of_isUniversalSolution hA v w hv
    (fun _ : Fin 1 ↦ nonNormalChartEquation k) (by rw [Set.range_const])
    (isUniversalSolution_nonNormalChart k) {0, 2} (by decide) fun a ha ↦ by
      obtain rfl | rfl : a = 0 ∨ a = 2 := by simpa using ha
      exacts [⟨2, rfl⟩, ⟨1, rfl⟩]
  exact ⟨m, hm, hr, h⟩

/-- The chart $x_3 = 1$, $l_1 = 1$ of the second surface. -/
theorem exists_isOpenImmersion_transposeChart
    (hA : HasCoordinateMatrix σ partnerMatrix.{u}.transpose) :
    ∃ m : Spec (.of (MvPolynomial (Fin 3) k ⧸ Ideal.span {transposeChartEquation k})) ⟶
        projectiveBundle _ Q,
      IsOpenImmersion m ∧ Set.range m = bundleChart hA v (⟨3⟩ : CoordinateIndex.{u}) 1 ∧
      ∀ p : PrimeSpectrum (MvPolynomial (Fin 3) k ⧸ Ideal.span {transposeChartEquation k}),
        p.asIdeal ∈ minimalPrimes _ → m (p : Spec (.of _)) ∈ cubicOpen Q := by
  obtain ⟨m, hm, hr, -, h⟩ := exists_isOpenImmersion_bundleChart_of_isUniversalSolution hA v w hv
    (fun _ : Fin 1 ↦ transposeChartEquation k) (by rw [Set.range_const])
    (isUniversalSolution_transposeChart k) {0, 2} (by decide) fun a ha ↦ by
      obtain rfl | rfl : a = 0 ∨ a = 2 := by simpa using ha
      exacts [⟨2, rfl⟩, ⟨0, rfl⟩]
  exact ⟨m, hm, hr, h⟩

end Charts

variable [Q.IsFiniteType] (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
  (g : projectiveBundle _ Q ⟶ Spec (.of k)) [LocallyOfFiniteType g] {y : projectiveBundle _ Q}
  (hy : ∀ j, projectiveBundleToBase _ Q y ∈
    coordinateOpen (Spec (.of k)) (j : CoordinateIndex.{u}))

include w hv h₂ h₃ hy

/-- **The first surface is integral of dimension two and a local complete intersection.** -/
theorem isIntegral_first (hA : HasCoordinateMatrix σ partnerMatrix.{u}) :
    IsIntegral (projectiveBundle _ Q) ∧ topologicalKrullDim (projectiveBundle _ Q) = 2 ∧
      Scheme.IsLocalCompleteIntersectionOver k g := by
  refine (isCubicOverComplement_first v w hv hA).isIntegral g h₂ h₃ hy fun z hz ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_bundleChart hA v w z _ hz
  match i with
  | 0 =>
    obtain ⟨m, hm, hr, -, h⟩ := exists_isOpenImmersion_regularChart v w hv hA
    exact ⟨3, 1, rfl, fun _ ↦ regularChartEquation k, _, by rw [Set.range_const], m, hm, hr ▸ hi, h⟩
  | 1 =>
    obtain ⟨m, hm, hr, -, h⟩ := exists_isOpenImmersion_singularChart v w hv hA
    exact ⟨4, 2, rfl, singularChartEquation k, _, rfl, m, hm, hr ▸ hi, h⟩

/-- **The second surface is integral of dimension two and a local complete intersection.** -/
theorem isIntegral_second (hA : HasCoordinateMatrix σ partnerMatrix.{u}.transpose) :
    IsIntegral (projectiveBundle _ Q) ∧ topologicalKrullDim (projectiveBundle _ Q) = 2 ∧
      Scheme.IsLocalCompleteIntersectionOver k g := by
  refine (isCubicOverComplement_second v w hv hA).isIntegral g h₂ h₃ hy fun z hz ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_bundleChart hA v w z _ hz
  match i with
  | 0 =>
    obtain ⟨m, hm, hr, h⟩ := exists_isOpenImmersion_nonNormalChart v w hv hA
    exact ⟨3, 1, rfl, fun _ ↦ nonNormalChartEquation k, _, by rw [Set.range_const], m, hm, hr ▸ hi,
      h⟩
  | 1 =>
    obtain ⟨m, hm, hr, h⟩ := exists_isOpenImmersion_transposeChart v w hv hA
    exact ⟨3, 1, rfl, fun _ ↦ transposeChartEquation k, _, by rw [Set.range_const], m, hm, hr ▸ hi,
      h⟩

end DCAG.DeterminantalPartners
