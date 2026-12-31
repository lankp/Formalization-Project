/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/PlaneCurveGenus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Lasker
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.CohomologyOfSchemes.HypersurfaceCohomology
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyMonomial
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Smooth
public import SchemeTheory.ConstructionsOfSchemes.ProjQuotientChartIdeal.Basic
public import SchemeTheory.Divisors.AssociatedPoints.EmbeddedCharacterization
public import SchemeTheory.Divisors.CodimOneSubscheme.ProjHeightOne
public import SchemeTheory.Divisors.ProjectiveSpace.IdealSheafOfHypersurface
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# The cohomology of the twists of the projective plane

Let $k$ be a field.  The group $H^2(\mathbb{P}^2_k, \mathcal{O}(-d))$ has the Laurent monomials
$T_0^{e_0} T_1^{e_1} T_2^{e_2}$ of degree $-d$ with all $e_i < 0$ as a basis.  They correspond to
the monomials of degree $d - 3$, so that the dimension is $(d - 1)(d - 2)/2$, the genus of a plane
curve of degree $d$.

## Main definitions

* `MvPolynomial.homogeneousSubmoduleZeroEquiv`: the homogeneous polynomials of degree zero are the
  constants.
* `DCAG.ProjectiveSpace.Cohomology.twistCohomologyZeroEquivBase`: $H^0(\mathbb{P}^n_k,
  \mathcal{O}) = k$.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.finrank_twistCohomology_plane_top`:
  $\dim_k H^2(\mathbb{P}^2_k, \mathcal{O}(-d)) = (d - 1)(d - 2)/2$.

## References

* [Stacks Project, Tag 0BYD](https://stacks.math.columbia.edu/tag/0BYD)
* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Finsupp TopologicalSpace
open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.ProjectiveSpace.Cohomology

universe u

/-! ### Counting monomials of a fixed degree -/

namespace MvPolynomial

/-- There are $\binom{\#\sigma + N - 1}{N}$ monomials of degree $N$ in the variables $\sigma$. -/
private theorem nat_card_degree_eq (σ : Type*) [Fintype σ] (N : ℕ) :
    Nat.card {m : σ →₀ ℕ | m.degree = N} = (Fintype.card σ + N - 1).choose N := by
  classical
  have h : {m : σ →₀ ℕ | m.degree = N} = ↑((Finset.univ : Finset σ).finsuppAntidiag N) := by
    ext m
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [Nat.card_coe_set_eq, h, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ]

/-- There is at most one exponent vector of degree zero. -/
instance subsingletonDegreeZero (σ : Type*) : Subsingleton {m : σ →₀ ℕ | m.degree = 0} :=
  ⟨fun a b ↦ Subtype.ext (((Finsupp.degree_eq_zero_iff _).1 a.2).trans
    ((Finsupp.degree_eq_zero_iff _).1 b.2).symm)⟩

/-- The homogeneous polynomials of degree zero are the constants. -/
def homogeneousSubmoduleZeroEquiv (σ : Type*) (R : Type u) [CommRing R] :
    homogeneousSubmodule σ R 0 ≃ₗ[R] R :=
  (basisHomogeneousSubmodule σ R 0).repr.trans
    (Finsupp.uniqueLinearEquiv R R (⟨0, by simp⟩ : {m : σ →₀ ℕ | m.degree = 0}))

end MvPolynomial

/-! ### The cohomology of the twists of the structure sheaf of the projective plane -/

namespace DCAG.ProjectiveSpace.Cohomology

/-- Let $e_0, \dots, e_n < 0$ be integers with $\sum e_i = -d$.  Then
$\sum (-e_i - 1) = d - (n + 1)$. -/
private theorem sum_toNat (n d : ℕ) (e : Fin (n + 1) → ℤ)
    (h1 : (∑ i, e i) = -(d : ℤ)) (h2 : ∀ i, e i < 0) :
    (∑ i, (-e i - 1).toNat) = d - (n + 1) := by
  have key : ((∑ i, (-e i - 1).toNat : ℕ) : ℤ) = (d : ℤ) - (n + 1) := by
    push_cast
    rw [Finset.sum_congr rfl (fun i _ ↦ Int.toNat_of_nonneg (by have := h2 i; lia))]
    simp [Finset.sum_sub_distrib, h1]
  lia

/-- The Laurent monomials of degree $-d$ in $n + 1$ variables with all exponents $e_i$ negative
correspond to the monomials of degree $d - (n + 1)$, by $e \mapsto (-e_i - 1)_i$. -/
private def negativeLaurentMonomialsEquivMonomials (n d : ℕ) (hd : n + 1 ≤ d) :
    negativeLaurentMonomials n (-(d : ℤ)) ≃
      {m : Fin (n + 1) →₀ ℕ | m.degree = d - (n + 1)} where
  toFun e := ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (-e.1 i - 1).toNat), by
    have h := e.2
    rw [mem_negativeLaurentMonomials] at h
    simp only [Set.mem_ofPred_eq, Finsupp.degree_eq_sum]
    simpa using sum_toNat n d e.1 h.1 h.2⟩
  invFun m := ⟨fun i ↦ -(m.1 i : ℤ) - 1, by
    have hm := m.2
    simp only [Set.mem_ofPred_eq, Finsupp.degree_eq_sum] at hm
    rw [mem_negativeLaurentMonomials]
    refine ⟨?_, fun i ↦ by lia⟩
    have hz : ((∑ i, m.1 i : ℕ) : ℤ) = (d : ℤ) - (n + 1) := by rw [hm]; lia
    push_cast at hz
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp
    linarith⟩
  left_inv e := by
    have h := e.2
    rw [mem_negativeLaurentMonomials] at h
    apply Subtype.ext
    funext i
    have := h.2 i
    simp
    lia
  right_inv m := by
    apply Subtype.ext
    ext i
    simp

/-- There are $(d - 1)(d - 2)/2$ Laurent monomials of degree $-d$ in three variables with all
exponents negative. -/
private theorem nat_card_negativeLaurentMonomials_plane (d : ℕ) :
    Nat.card (negativeLaurentMonomials 2 (-(d : ℤ))) = (d - 1) * (d - 2) / 2 := by
  rcases le_or_gt 3 d with hd | hd
  · rw [Nat.card_eq_of_bijective _ (negativeLaurentMonomialsEquivMonomials 2 d hd).bijective,
      MvPolynomial.nat_card_degree_eq]
    rw [show Fintype.card (Fin 3) + (d - 3) - 1 = d - 1 by simp; lia,
      show d - 3 = (d - 1) - 2 by lia, Nat.choose_symm (by lia), Nat.choose_two_right,
      Nat.sub_sub]
  · have he : negativeLaurentMonomials 2 (-(d : ℤ)) = ∅ :=
      (negativeLaurentMonomials_eq_empty_iff 2 (-(d : ℤ))).2 (by push_cast; lia)
    rw [he, show d - 2 = 0 by lia]
    simp

/-- $\dim_k H^2(\mathbb{P}^2_k, \mathcal{O}(-d)) = (d - 1)(d - 2)/2$. -/
theorem finrank_twistCohomology_plane_top (k : Type u) [Field k] (d : ℕ) :
    Module.finrank k (twistCohomology k 2 (-(d : ℤ)) 2) = (d - 1) * (d - 2) / 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have := ModuleCat.subsingleton_of_isZero (isZero_twistCohomology k 2 (0 : ℤ) 2 (by norm_num))
    rw [show -((0 : ℕ) : ℤ) = 0 by norm_num]
    exact Module.finrank_zero_of_subsingleton
  · rw [(twistCohomologyIsoNegative k 2 (-(d : ℤ)) (by lia)).toLinearEquiv.finrank_eq,
      Module.finrank_eq_nat_card_basis (negativeTwistPartBasis k 2 (-(d : ℤ))),
      nat_card_negativeLaurentMonomials_plane]

/-- $H^0(\mathbb{P}^n_k, \mathcal{O}) = k$. -/
def twistCohomologyZeroEquivBase (k : Type u) [Field k] (n : ℕ) :
    twistCohomology k n 0 0 ≃ₗ[k] k :=
  (twistCohomologyIsoHomogeneous k n 0 le_rfl).toLinearEquiv.trans
    (MvPolynomial.homogeneousSubmoduleZeroEquiv (Fin (n + 1)) k)

/-- $H^0(\mathbb{P}^2_k, \mathcal{O}(-d)) = 0$ for $d > 0$. -/
theorem isZero_twistCohomology_plane_zero (k : Type u) [Field k] {d : ℕ} (hd : 0 < d) :
    IsZero (twistCohomology k 2 (-(d : ℤ)) 0) :=
  isZero_twistCohomology k 2 (-(d : ℤ)) 0 (by
    refine not_or.2 ⟨fun h ↦ ?_, by simp⟩
    have : (0 : ℤ) ≤ -(d : ℤ) := h.2
    lia)

/-- $H^1(\mathbb{P}^2_k, \mathcal{O}(e)) = 0$ for every integer $e$. -/
theorem isZero_twistCohomology_plane_one (k : Type u) [Field k] (e : ℤ) :
    IsZero (twistCohomology k 2 e 1) :=
  isZero_twistCohomology k 2 e 1 (by simp)

end DCAG.ProjectiveSpace.Cohomology

end
