/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.DeterminantalPartners.Integral
import Preliminaries.CommutativeAlgebra.MvPolynomial.IdealOfVars
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.BundleChartPoint
import SchemeTheory.Varieties.JacobianCriterion
import SchemeTheory.Varieties.NormalAffineChart

/-!
# The first surface is normal and the second is not

The first surface is regular over the complement of $o = (0 : 0 : 0 : 1)$ and at the points over $o$
with $l_0 \ne 0$. The remaining chart is a complete intersection of dimension two which is regular
outside one point, hence normal. A chart of the second surface is $s_2^2 = (t^3 - 1) s_1^2$, which
is not regular in codimension one, hence not normal.

## Main results

* `DCAG.DeterminantalPartners.isIntegrallyClosed_stalk_first`: the first surface is normal.
* `DCAG.DeterminantalPartners.not_forall_isIntegrallyClosed_stalk_second`: the second
  surface is not normal.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TopologicalSpace
open DCAG.RelativeProj

universe u

namespace DCAG.DeterminantalPartners

variable {k : Type u} [Field k]

/-- On the chart $x_3 = 1$, $l_0 = 1$ the first surface is regular at the points over $o$. -/
private theorem isRegularLocalRing_regularChart
    (p : Ideal (MvPolynomial (Fin 3) k ⧸ Ideal.span {regularChartEquation k})) [p.IsPrime]
    (h : Ideal.Quotient.mk _ (X 1) ∈ p) : IsRegularLocalRing (Localization.AtPrime p) := by
  refine isRegularLocalRing_localization_of_pderiv_notMem (regularChartEquation k) 1 p fun h' ↦ ?_
  have h2 : pderiv 1 (regularChartEquation k) = 4 * (X 1 ^ 2 + X 2 ^ 2) * X 0 ^ 3 * X 1 + 1 := by
    simp [regularChartEquation, pderiv_X]
    ring
  rw [h2, map_add, map_mul, map_one] at h'
  exact (Ideal.ne_top_iff_one p).1 (Ideal.IsPrime.ne_top ‹_›)
    ((p.add_mem_iff_right (p.mul_mem_left _ h)).1 h')

variable {N E Q : (projectiveThreeSpace (Spec (.of k))).Modules}
  [Q.IsQuasicoherent] {σ : N ⟶ E} (v : E ⟶ Q) [Epi v] (w : σ ≫ v = 0)
  (hv : IsColimit (CokernelCofork.ofπ v w)) [Q.IsFiniteType] (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
  (g : projectiveBundle _ Q ⟶ Spec (.of k)) [LocallyOfFiniteType g] {y : projectiveBundle _ Q}
  (hy : ∀ j, projectiveBundleToBase _ Q y ∈
    coordinateOpen (Spec (.of k)) (j : CoordinateIndex.{u}))

include w hv h₂ h₃ hy g

/-- The chart $x_3 = 1$, $l_1 = 1$ of the first surface is a normal ring. It is a complete
intersection of dimension two and regular outside the origin: over $\mathbf{P}^3 \setminus \{o\}$
the surface is regular, and at the points over $o$ with $l_0 \ne 0$ the Jacobian criterion
applies. -/
private theorem isNormalRing_singularChart (hA : HasCoordinateMatrix σ partnerMatrix.{u})
    {m : Spec (.of (MvPolynomial (Fin 4) k ⧸
      Ideal.span (Set.range (singularChartEquation k)))) ⟶ projectiveBundle _ Q} [IsOpenImmersion m]
    [Nonempty (Spec (.of (MvPolynomial (Fin 4) k ⧸
      Ideal.span (Set.range (singularChartEquation k)))))]
    (h : ∀ p : PrimeSpectrum
        (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range (singularChartEquation k))),
      m (p : Spec (.of _)) ∉ cubicOpen Q → ∀ r : Fin 3, Ideal.Quotient.mk _
        (coordinateVector.{u} (X 0) (X 1) (X 2) 1 ⟨r.castSucc⟩) ∈ p.asIdeal) :
    IsNormalRing (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range (singularChartEquation k))) := by
  obtain ⟨_, hd, -⟩ := isIntegral_first v w hv h₂ h₃ g hy hA
  have := isDomain_of_isOpenImmersion m
  have hd' := (ringKrullDim_eq_of_isOpenImmersion m g).trans hd
  have := isMaximal_map_idealOfVars (f := singularChartEquation k)
    (by intro l; fin_cases l <;> simp)
  refine (isLocalCompleteIntersection_quotient hd').isNormalRing_of_forall_ne hd'.ge
    ((idealOfVars (Fin 4) k).map (Ideal.Quotient.mk _)) fun p hp hne ↦ ?_
  by_cases hz : m (⟨p, hp⟩ : PrimeSpectrum _) ∈ cubicOpen Q
  · obtain ⟨e⟩ := nonempty_ringEquiv_stalk m (⟨p, hp⟩ : PrimeSpectrum _)
    have := (isCubicOverComplement_first v w hv hA).isRegularLocalRing h₂ h₃ _ hz
    exact IsRegularLocalRing.of_ringEquiv e.symm
  have hX := h ⟨p, hp⟩ hz
  refine isRegularLocalRing_of_X_three_notMem (hX 0) fun h3 ↦ hne ?_
  refine (Ideal.IsMaximal.eq_of_le ‹_› hp.ne_top ?_).symm
  rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  exacts [hX 0, hX 1, hX 2, h3]

/-- **The first surface is normal.** -/
theorem isIntegrallyClosed_stalk_first (hA : HasCoordinateMatrix σ partnerMatrix.{u})
    (z : projectiveBundle _ Q) : IsIntegrallyClosed ((projectiveBundle _ Q).presheaf.stalk z) := by
  by_cases hz : z ∈ cubicOpen Q
  · have := (isCubicOverComplement_first v w hv hA).isRegularLocalRing h₂ h₃ z hz
    exact isIntegrallyClosed_of_isRegularLocalRing _
  obtain ⟨⟨j⟩, hj⟩ := exists_mem_coordinateOpen (projectiveBundleToBase _ Q z)
  induction j using Fin.lastCases with
  | cast r => exact absurd (Opens.mem_iSup.2 ⟨r, hj⟩) hz
  | last =>
    obtain ⟨i, hi⟩ := exists_mem_bundleChart hA v w z _ hj
    match i with
    | 0 =>
      obtain ⟨m, hm, hr, h, -⟩ := exists_isOpenImmersion_regularChart v w hv hA
      obtain ⟨p, rfl⟩ : z ∈ Set.range m := hr ▸ hi
      obtain ⟨e⟩ := nonempty_ringEquiv_stalk m p
      have : (PrimeSpectrum.asIdeal p).IsPrime := PrimeSpectrum.isPrime p
      have := isRegularLocalRing_regularChart (PrimeSpectrum.asIdeal p) (h p hz 1)
      have := IsRegularLocalRing.of_ringEquiv e
      exact isIntegrallyClosed_of_isRegularLocalRing _
    | 1 =>
      obtain ⟨m, hm, hr, h, -⟩ := exists_isOpenImmersion_singularChart v w hv hA
      obtain ⟨p, rfl⟩ : z ∈ Set.range m := hr ▸ hi
      have : Nonempty (Spec (.of (MvPolynomial (Fin 4) k ⧸
        Ideal.span (Set.range (singularChartEquation k))))) := ⟨p⟩
      exact isIntegrallyClosed_stalk_of_isNormalRing m
        (isNormalRing_singularChart v w hv h₂ h₃ g hy hA h) p

/-- **The second surface is not normal.** -/
theorem not_forall_isIntegrallyClosed_stalk_second
    (hA : HasCoordinateMatrix σ partnerMatrix.{u}.transpose) :
    ¬ ∀ z : projectiveBundle _ Q, IsIntegrallyClosed ((projectiveBundle _ Q).presheaf.stalk z) := by
  intro h
  have := (isIntegral_second v w hv h₂ h₃ g hy hA).1
  obtain ⟨m, hm, -⟩ := exists_isOpenImmersion_nonNormalChart v w hv hA
  exact not_isNormalRing_quotient k (isNormalRing_of_isIntegrallyClosed_stalk m h)

end DCAG.DeterminantalPartners
