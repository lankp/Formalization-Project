/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.AcyclicClosureExistence
public import Preliminaries.DividedPowerAlgebra.TateResolution.IdealSubmodule
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableTensor
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.AcyclicClosureMinimal
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumberTor
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.Deviation

/-!
# The variables of an acyclic closure and the deviations

Let $R\langle X\rangle$ be an acyclic closure of the residue field `k` of a local ring `R`.  The
number of its variables of degree `n` is the deviation $\varepsilon_n(R)$.

## Main results

* `…GradedDividedPowerPolynomial.X_pow_dvd_rankSeries_sub`: the product formula for the rank series
  of $k\langle X\rangle$.
* `…Resolution.IsAcyclicClosure.torIsoFiber`:
  $\operatorname{Tor}^R(k,k)=H(k\otimes_RR\langle X\rangle)=k\langle X\rangle$.
* `…Resolution.IsAcyclicClosure.deviation_eq`: the number of variables of degree `n` is
  $\varepsilon_n(R)$.
* `…Resolution.IsAcyclicClosure.finite_iff_eventually_deviation_eq_zero`: an acyclic closure has
  finitely many variables if and only if $\varepsilon_n(R)=0$ for all large `n`.
* `…Resolution.X_pow_dvd_poincareSeries_sub_of_isMinimal`: the Poincaré series as a product over the
  variables of a minimal algebra resolution.
* `IsLocalRing.deviation_nonneg`: the deviations of a Noetherian local ring are non-negative.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Theorem 7.1.3.
* [Gul68] T. H. Gulliksen, *A proof of the existence of minimal R-algebra resolutions*, Corollary 1.

## Tags

acyclic closure, deviations, Poincaré series
-/

@[expose] public section

universe u v w

open CategoryTheory IsLocalRing PowerSeries TensorProduct

namespace DividedPowers.TateResolution

namespace GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} (G : GradedDividedPowerPolynomial 𝒜 γ ι)

/-- Let $R\to P$ be bijective and let there be finitely many variables in each degree.  The rank
series of $k\langle X\rangle=P\langle X\rangle\otimes k$ is
$\prod_xp_{|x|}(t)=\prod_hp_h(t)^{\operatorname{card}X_h}$, where $X_h$ is the set of variables of
degree `h`, stated modulo $t^{n+1}$ for each `n`: "the coefficient of $t^n$ depends only on the
first $n$ factors" ([Avr98, Theorem 7.1.3], proof). -/
theorem X_pow_dvd_rankSeries_sub (k : Type w) [Field k] [Algebra R k]
    (hP : Function.Bijective (algebraMap R P)) [∀ i, Finite (G.indices i)] (n : ℕ) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣ GradedModule.rankSeries k (fun m ↦ k ⊗[R] 𝒜 m) -
      partialProduct (fun h ↦ (Nat.card (G.indices (h - 1)) : ℤ)) n := by
  classical
  have := fun i ↦ Fintype.ofFinite (G.indices i)
  let s : Finset G.Variable := (Finset.range n).sigma fun _ ↦ Finset.univ
  have hs (i : G.Variable) : i ∈ s ↔ G.varDegree i ≤ n := by
    simp [s, varDegree]
  have hprod : partialProduct (fun h ↦ (Nat.card (G.indices (h - 1)) : ℤ)) n =
      ∏ i ∈ s, productFactor (G.varDegree i) := by
    rw [partialProduct, Finset.prod_sigma, Finset.range_eq_Ico]
    refine (Finset.prod_Ico_add' (fun h ↦ productFactor h ^ (Nat.card (G.indices (h - 1)) : ℤ))
      0 n 1).symm.trans ?_
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [varDegree]
  refine X_pow_dvd_iff.2 fun m hm ↦ ?_
  have hm' : 𝒜 m = G.stageGrade s m := le_antisymm
    (fun x hx ↦ ⟨hx, G.mem_stage_of_mem hx fun i hi ↦ (hs i).2 (by lia)⟩) fun x hx ↦ hx.1
  rw [map_sub, hprod, ← G.rankSeries_fiber k hP s, GradedModule.coeff_rankSeries,
    GradedModule.coeff_rankSeries, hm', sub_self]

end GradedDividedPowerPolynomial

namespace Resolution

attribute [local instance] Resolution.ring Resolution.algebra Resolution.graded Resolution.strict

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {φ : MvPolynomial PEmpty.{u + 1} R →ₐ[R] ResidueField R}
  {T : Resolution R (ResidueField R) PEmpty.{u + 1} φ}

/-- **$\operatorname{Tor}^R(k,k)=H(k\otimes_RR\langle X\rangle)=k\langle X\rangle$** for an acyclic
closure $R\langle X\rangle$ of the residue field `k`, in degree `n` ([Avr98, Theorem 7.1.3], proof:
"By the minimality of $R\langle X\rangle$ established in Theorem 6.3.5, we have equalities"). -/
noncomputable def IsAcyclicClosure.torIsoFiber (hT : T.IsAcyclicClosure) (n : ℕ) :
    ((Tor (ModuleCat.{u} R) n).obj (ModuleCat.of R (ResidueField R))).obj
      (ModuleCat.of R (ResidueField R)) ≅ ModuleCat.of R (ResidueField R ⊗[R] T.grade n) :=
  torResidueFieldIso (T.projectiveResolution (surjective_residueField φ)) (fun n ↦ by
    rw [show (T.projectiveResolution _).complex.d (n + 1) n = _ from T.complex_d n]
    exact T.range_differentialAt_le_smul_top
      (T.isAcyclicClosure_iff_variableCoeffs_eq_zero.1 hT) n) n

/-- The Betti number $\beta_n^R(k)$, which is defined with $\operatorname{Ext}^n_R(k,k)$, is the
length of $\operatorname{Tor}^R_n(k,k)$, for a local ring with an acyclic closure of the residue
field `k` with finitely many variables of each degree. -/
theorem IsAcyclicClosure.length_tor_eq_bettiNumber (hT : T.IsAcyclicClosure)
    [hfin : ∀ i, Finite (T.polynomialIndices i)] (n : ℕ) :
    Module.length R (((Tor (ModuleCat.{u} R) n).obj (ModuleCat.of R (ResidueField R))).obj
      (ModuleCat.of R (ResidueField R))) = bettiNumber R (ResidueField R) n := by
  have hφ := surjective_residueField φ
  have : ∀ i, Finite (T.polynomial.indices i) := hfin
  have (n : ℕ) : Module.Free R ((T.projectiveResolution hφ).complex.X n) := T.free n
  have (n : ℕ) : Module.Finite R ((T.projectiveResolution hφ).complex.X n) :=
    T.polynomial.finite_grade n
  refine length_tor_residueField_eq_bettiNumber_of_range_le_smul_top (T.projectiveResolution hφ)
    (fun n ↦ ?_) n
  rw [show (T.projectiveResolution hφ).complex.d (n + 1) n = _ from T.complex_d n]
  exact T.range_differentialAt_le_smul_top (T.isAcyclicClosure_iff_variableCoeffs_eq_zero.1 hT) n

/-- Over a Noetherian local ring with residue field `k`, the length of $\operatorname{Tor}^R_n(k,k)$
is the Betti number $\beta_n^R(k)$, which is defined with $\operatorname{Ext}^n_R(k,k)$. -/
theorem _root_.IsLocalRing.length_tor_residueField_residueField_eq_bettiNumber (R : Type u)
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (n : ℕ) :
    Module.length R (((Tor (ModuleCat.{u} R) n).obj (ModuleCat.of R (ResidueField R))).obj
      (ModuleCat.of R (ResidueField R))) = bettiNumber R (ResidueField R) n := by
  obtain ⟨φ, T, hT, hfin⟩ := exists_isAcyclicClosure_residueField R
  exact hT.length_tor_eq_bettiNumber n

namespace IsAcyclicClosure

/-- The Betti number $\beta_n^R(k)$ is the rank of $k\langle X\rangle_n$ over `k`. -/
theorem bettiNumber_eq_finrank_fiber (hT : T.IsAcyclicClosure)
    [hfin : ∀ i, Finite (T.polynomialIndices i)] (n : ℕ) :
    bettiNumber R (ResidueField R) n =
      Module.finrank (ResidueField R) (ResidueField R ⊗[R] T.grade n) := by
  have : ∀ i, Finite (T.polynomial.indices i) := hfin
  have := T.free n
  have : Module.Finite R (T.grade n) := T.polynomial.finite_grade n
  have h := (hT.length_tor_eq_bettiNumber n).symm.trans
    ((hT.torIsoFiber n).toLinearEquiv.length_eq.trans (length_residueField_tensorProduct _))
  rw [Module.finrank_baseChange]
  exact_mod_cast h

/-- The Poincaré series of `k` is $\prod_h p_h(t)^{\operatorname{card}X_h}$, for the set $X_h$ of
the variables of degree `h` of an acyclic closure of `k`; stated modulo $t^{n+1}$ for each `n`. -/
theorem X_pow_dvd_poincareSeries_sub (hT : T.IsAcyclicClosure)
    [hfin : ∀ i, Finite (T.polynomialIndices i)] (n : ℕ) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣ poincareSeries R (ResidueField R) -
      partialProduct (fun h ↦ (Nat.card (T.polynomialIndices (h - 1)) : ℤ)) n := by
  have : ∀ i, Finite (T.polynomial.indices i) := hfin
  have hP : Function.Bijective (algebraMap R (MvPolynomial PEmpty.{u + 1} R)) := by
    convert (MvPolynomial.isEmptyAlgEquiv R PEmpty.{u + 1}).symm.bijective
    exact funext fun r ↦ ((MvPolynomial.isEmptyAlgEquiv R PEmpty.{u + 1}).symm.commutes r).symm
  convert! T.polynomial.X_pow_dvd_rankSeries_sub (ResidueField R) hP n using 2
  ext j
  rw [coeff_poincareSeries, GradedModule.coeff_rankSeries, hT.bettiNumber_eq_finrank_fiber]

/-- **[Avr98, Theorem 7.1.3].** The number of variables of degree `n + 1` of an acyclic closure of
the residue field `k` of a local ring `R` is the deviation $\varepsilon_{n+1}(R)$.

Source statement: "If $R\langle X\rangle$ is an acyclic closure of $k$ over $R$, then
$\operatorname{card}X_n=\varepsilon_n(R)$ for $n\in\mathbb Z$."

For $n\le0$ both numbers are zero: `deviation_zero`, and the variables have positive degree.  As in
the source, there are finitely many variables of each degree.  The Betti numbers are the lengths of
$\operatorname{Ext}^n_R(k,k)$; they are those of $\operatorname{Tor}^R_n(k,k)$, as in the source, by
`length_tor_residueField_residueField_eq_bettiNumber`. -/
@[paper Avr98 "7.1.3"]
theorem deviation_eq (hT : T.IsAcyclicClosure) [hfin : ∀ i, Finite (T.polynomialIndices i)]
    (n : ℕ) :
    deviation R (n + 1) = Nat.card (T.polynomialIndices n) :=
  deviation_eq_of_forall_X_pow_dvd (e := fun h ↦ (Nat.card (T.polynomialIndices (h - 1)) : ℤ))
    hT.X_pow_dvd_poincareSeries_sub n.succ_ne_zero

/-- An acyclic closure of the residue field with finitely many variables of each degree has finitely
many variables if and only if $\varepsilon_n(R)=0$ for all large `n`. -/
theorem finite_iff_eventually_deviation_eq_zero (hT : T.IsAcyclicClosure)
    [hfin : ∀ i, Finite (T.polynomialIndices i)] :
    Finite (Σ n, T.polynomialIndices n) ↔ ∃ N, ∀ n ≥ N, deviation R n = 0 := by
  have h0 (n : ℕ) : deviation R (n + 1) = 0 ↔ IsEmpty (T.polynomialIndices n) := by
    rw [hT.deviation_eq, Nat.cast_eq_zero, Finite.card_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨N, hN⟩ := (Set.finite_range fun i : Σ n, T.polynomialIndices n ↦ i.1).bddAbove
    refine ⟨N + 2, fun n hn ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by lia)
    refine (h0 n).2 ⟨fun i ↦ ?_⟩
    have : n ≤ N := hN ⟨⟨n, i⟩, rfl⟩
    lia
  · rintro ⟨N, hN⟩
    refine Finite.of_injective (β := Σ n : Fin N, T.polynomialIndices n)
      (fun i ↦ ⟨⟨i.1, ?_⟩, i.2⟩) ?_
    · by_contra hi
      exact ((h0 i.1).1 (hN _ (by lia))).false i.2
    · rintro ⟨n, i⟩ ⟨m, j⟩ h
      obtain rfl : n = m := congrArg (fun k : Σ n : Fin N, T.polynomialIndices n ↦ (k.1 : ℕ)) h
      simpa using h

end IsAcyclicClosure

variable (T) in
/-- A minimal algebra resolution of the residue field is an acyclic closure: if $dX\subseteq
\mathfrak mX$, the variables have coefficients in $\mathfrak m$ in the boundaries of the
variables. -/
theorem isAcyclicClosure_of_differential_mem_idealSubmodule
    (h : ∀ x, T.differential x ∈ idealSubmodule T.coefficient
      (maximalIdeal (MvPolynomial PEmpty.{u + 1} R))) : T.IsAcyclicClosure := by
  obtain ⟨_, -⟩ := T.polynomial.exists_linearOrder_monotone_varDegree
  refine T.isAcyclicClosure_iff_variableCoeffs_eq_zero.2 fun i j ↦ ?_
  have hd : T.differential (T.polynomial.generator j) ∈ T.grade j.1 :=
    T.dga.d_mem (T.polynomial.generator_mem j)
  obtain ⟨c, hc, hcx⟩ := T.polynomial.exists_monomialSumMap_eq_of_mem hd
  have hmem := T.polynomial.standardCoeffs_mem_of_mem_idealSubmodule (h (T.polynomial.generator j))
    (Finsupp.single i 1)
  rw [← hcx, T.polynomial.standardCoeffs_monomialSumMap hc] at hmem
  rw [← hcx, T.polynomial.variableCoeffs_monomialSumMap, ← RingHom.mem_ker, ker_eq_maximalIdeal]
  exact hmem

variable (T) in
/-- **Corollary 1** ([Gul68]). The Betti series of a local ring as a product.

Source statement: "The Betti-series of $R$ may be written in the form
$$B(R)=\frac{(1+Z)^{n_1}(1+Z^3)^{n_3}\cdots}{(1-Z^2)^{n_2}(1-Z^4)^{n_4}\cdots},$$
where $n_q$ $q=1,2,\dots$ is the number of adjoined variables of degree $q$ in a minimal $R$-algebra
resolution."

The Betti series is the Poincaré series of the residue field; its coefficients are the lengths of
$\operatorname{Tor}^R_p(k,k)$ by `IsLocalRing.length_tor_residueField_residueField_eq_bettiNumber`.
The infinite product is given by its partial products: the series is congruent modulo $Z^{n+1}$ to
the product of the factors with $q\le n$, for every `n`. As in the source, there are finitely many
variables of each degree. -/
@[paper Gul68 "Corollary 1"]
theorem X_pow_dvd_poincareSeries_sub_of_isMinimal
    (h : ∀ x, T.differential x ∈ idealSubmodule T.coefficient
      (maximalIdeal (MvPolynomial PEmpty.{u + 1} R)))
    [∀ i, Finite (T.polynomialIndices i)] (n : ℕ) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣ poincareSeries R (ResidueField R) -
      partialProduct (fun q ↦ (Nat.card (T.polynomialIndices (q - 1)) : ℤ)) n :=
  (T.isAcyclicClosure_of_differential_mem_idealSubmodule h).X_pow_dvd_poincareSeries_sub n

/-- **[Avr98, Corollary 7.1.4].** The deviations of a Noetherian local ring are non-negative.

Source statement: "$\varepsilon_n(R)\ge0$ for all $n\in\mathbb Z$."

For $n\le0$ the deviation is zero by definition (`deviation_zero`). -/
@[paper Avr98 "7.1.4"]
theorem _root_.IsLocalRing.deviation_nonneg (R : Type u) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (n : ℕ) : 0 ≤ deviation R n := by
  cases n with
  | zero => rw [deviation_zero]
  | succ n =>
    obtain ⟨_, _, hT, _⟩ := exists_isAcyclicClosure_residueField R
    rw [hT.deviation_eq]
    exact Int.natCast_nonneg _

end Resolution
end DividedPowers.TateResolution
