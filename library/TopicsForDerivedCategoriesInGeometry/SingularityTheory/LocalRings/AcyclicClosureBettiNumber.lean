/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.CommutativeAlgebra.MvPolynomial.LocalRing
public import Preliminaries.CommutativeAlgebra.PolynomialGrowth.WeightedVariables
public import Preliminaries.DividedPowerAlgebra.TateResolution.StageHomologyBounded
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumberMinimal

/-!
# The Betti numbers of the residue field and the variables of a minimal Tate resolution

Let `R` be a local ring with residue field `k`, and let $R\langle X\rangle$ be a Tate resolution of
`k` (AxiomMath's `Resolution`, with no polynomial variables in degree zero) whose complex of
Γ-indecomposables is minimal: the coefficients of the variables in the boundaries of the variables
map to zero in `k`.  Then $R\langle X\rangle$ is a minimal resolution, the `n`-th Betti number of
`k` is the number of normal Γ-monomials of degree `n`, and `X` is finite if `R` is Noetherian and
the Betti numbers of `k` have polynomial growth.

## Main results

* `…Resolution.differential_mem_maximalIdeal_smul_top`: the resolution is minimal.
* `…Resolution.bettiNumber_residueField_eq_card_monomials`: the Betti numbers of `k` count the
  normal Γ-monomials.
* `…Resolution.finite_even_and_card_le`: if the Betti numbers are at most $c(n+1)^{d-1}$, there are
  at most `d` variables of even degree.
* `…Resolution.finite_variable_of_hasPolynomialGrowth`: under polynomial growth there are finitely
  many variables.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Sections 6.3 and 7.1.
* [Gul80] T. H. Gulliksen, *On the deviations of a local ring*, Theorem 2.3.

## Tags

Tate resolution, Betti number, polynomial growth, complete intersection
-/

public section

universe u v w
open IsLocalRing

namespace DividedPowers.TateResolution

namespace GradedDividedPowerPolynomial
variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P]
  [Algebra R P] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
  [IsStrictlyGradedComm 𝒜] {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}
  (G : GradedDividedPowerPolynomial 𝒜 γ ι)

/-- The number of exponent vectors of weight `n` on finitely many variables of even degree is at
most the number of normal Γ-monomials of degree `n`. -/
theorem ncard_weight_eq_le_card_monomials [∀ i, Finite (G.indices i)]
    (s : Finset {i : G.Variable // Even (G.varDegree i)}) (n : ℕ) :
    {ν : s → ℕ | ∑ i, ν i * G.varDegree i.1.1 = n}.ncard ≤ Nat.card (G.Monomials n) := by
  classical
  have := G.finite_monomials n
  let F : s ↪ G.Variable := ⟨fun i ↦ i.1.1, fun a b h ↦ Subtype.ext (Subtype.ext h)⟩
  let f (ν : s → ℕ) : G.Variable →₀ ℕ := (Finsupp.equivFunOnFinite.symm ν).embDomain F
  have hf (ν : s → ℕ) (hν : ∑ i, ν i * G.varDegree i.1.1 = n) : f ν ∈ G.monomialSet n := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · by_cases h : i ∈ Set.range F
      · obtain ⟨a, rfl⟩ := h
        exact absurd a.1.2 (Nat.not_even_iff_odd.2 hi)
      · simp only [f]
        rw [Finsupp.embDomain_of_notMem_range _ _ _ h]
        exact Nat.zero_le _
    · rw [weight, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp), ← hν]
      rfl
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun ν ↦ (⟨f ν.1, hf ν.1 ν.2⟩ : G.Monomials n)) ?_
  intro ν ν' h
  exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective
    (Finsupp.embDomain_injective F (congrArg Subtype.val h)))

/-- There are finitely many variables of each degree if the index sets of the variables are finite.
-/
theorem finite_setOf_varDegree_eq [∀ i, Finite (G.indices i)] (n : ℕ) :
    {i | G.varDegree i = n}.Finite := by
  refine (Set.finite_range fun a : G.indices (n - 1) ↦ (⟨n - 1, a⟩ : G.Variable)).subset ?_
  rintro ⟨m, a⟩ (rfl : m + 1 = n)
  exact ⟨a, rfl⟩

/-- Let `P⟨X⟩` be a resolution of the residue field of a Noetherian local ring with minimal complex
of Γ-indecomposables and finitely many variables in each degree. If there are finitely many
variables of even degree, there are finitely many variables ([Gul80, Theorem 2.3], by [Gul80,
Proposition 1.5]). -/
theorem finite_variable_of_finite_even [IsLocalRing P] [IsNoetherianRing P] (d : A →ₗ[R] A)
    [IsDifferentialGradedAlgebra 𝒜 d] [IsCompatibleWithDifferential γ d]
    (hexact : ∀ (m : ℕ) (a : A), 0 < m → a ∈ 𝒜 m → d a = 0 → ∃ b ∈ 𝒜 (m + 1), d b = a)
    (hJ : G.boundaryIdeal d = maximalIdeal P)
    (hmin : ∀ i j, G.variableCoeffs (d (G.generator j)) i ∈ maximalIdeal P)
    (hfin : ∀ n, {i | G.varDegree i = n}.Finite)
    (heven : Finite {i : G.Variable // Even (G.varDegree i)}) : Finite G.Variable := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ i, Even (G.varDegree i) → G.varDegree i ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun i : {i : G.Variable // Even (G.varDegree i)} ↦
      G.varDegree i.1).bddAbove
    exact ⟨B, fun i hi ↦ hB ⟨⟨i, hi⟩, rfl⟩⟩
  have hle (i : G.Variable) : G.varDegree i ≤ B + 1 := by
    rcases Nat.even_or_odd (G.varDegree i) with he | ho
    · exact (hB i he).trans (Nat.le_succ B)
    · by_contra hlt
      obtain ⟨i', he, hi, -⟩ := G.exists_even_varDegree_of_odd d hexact hJ
        (G.d_mem_idealSubmodule_of_variableCoeffs_mem d hexact hJ hmin) hfin i ho (by lia)
      have := hB i' he
      lia
  refine Set.finite_univ_iff.1 (((Finset.range (B + 2)).finite_toSet.biUnion
    fun n _ ↦ hfin n).subset fun i _ ↦ Set.mem_biUnion
      (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (hle i)))) rfl)
end GradedDividedPowerPolynomial

namespace Resolution

attribute [local instance] Resolution.ring Resolution.algebra Resolution.graded Resolution.strict
  Resolution.dga Resolution.compatible

/-- The differentials of the complex of a Tate resolution. -/
theorem complex_d {R S σ : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {φ : MvPolynomial σ R →ₐ[R] S} (T : Resolution R S σ φ) (n : ℕ) :
    T.complex.d (n + 1) n = ModuleCat.ofHom (T.differentialAt n) := by
  simp only [complex, ChainComplex.of_d]

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {φ : MvPolynomial PEmpty.{u + 1} R →ₐ[R] ResidueField R}
  (T : Resolution R (ResidueField R) PEmpty.{u + 1} φ)

/-- An algebra map from the polynomials in no variables to the residue field is surjective. -/
theorem surjective_residueField (φ : MvPolynomial PEmpty.{u + 1} R →ₐ[R] ResidueField R) :
    Function.Surjective φ := fun x ↦ by
  obtain ⟨r, rfl⟩ := residue_surjective x
  exact ⟨algebraMap R _ r, φ.commutes r⟩

/-- The kernel of the algebra map from the polynomials in no variables to the residue field is the
maximal ideal. -/
theorem ker_eq_maximalIdeal (φ : MvPolynomial PEmpty.{u + 1} R →ₐ[R] ResidueField R) :
    RingHom.ker φ = maximalIdeal (MvPolynomial PEmpty.{u + 1} R) :=
  eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ (surjective_residueField φ))

/-- The coefficients which are boundaries in a Tate resolution of the residue field form the maximal
ideal. -/
theorem boundaryIdeal_eq_maximalIdeal :
    T.polynomial.boundaryIdeal T.differential =
      maximalIdeal (MvPolynomial PEmpty.{u + 1} R) := by
  have haug (p) : T.augmentation (T.coefficient p) = φ p :=
    DFunLike.congr_fun T.augmentation_coefficient p
  rw [← ker_eq_maximalIdeal φ]
  ext p
  rw [GradedDividedPowerPolynomial.mem_boundaryIdeal, RingHom.mem_ker]
  constructor
  · rintro ⟨b, -, hb⟩
    exact (haug p).symm.trans (by rw [← hb]; exact T.augmentation_differential b)
  · exact fun hp ↦ T.exact_zero _ (T.polynomial.coefficient_mem p) ((haug p).trans hp)

variable {T} in
/-- If the differential of the complex of Γ-indecomposables vanishes over the residue field, then
the coefficients of the variables in $\partial x_j$ lie in the maximal ideal. -/
theorem variableCoeffs_mem_maximalIdeal
    (hmin : ∀ i j, φ (T.polynomial.variableCoeffs
      (T.differential (T.polynomial.generator j)) i) = 0) (i j) :
    T.polynomial.variableCoeffs (T.differential (T.polynomial.generator j)) i ∈
      maximalIdeal (MvPolynomial PEmpty.{u + 1} R) :=
  ker_eq_maximalIdeal φ ▸ RingHom.mem_ker.2 (hmin i j)

/-- The boundaries lie in $\mathfrak mR\langle X\rangle$, for a Tate resolution of the residue field
with minimal complex of Γ-indecomposables ([Avr98, Theorem 6.3.5]). -/
theorem differential_mem_maximalIdeal_smul_top
    (hmin : ∀ i j, φ (T.polynomial.variableCoeffs
      (T.differential (T.polynomial.generator j)) i) = 0) (a : T.A) :
    T.differential a ∈ maximalIdeal R • (⊤ : Submodule R T.A) := by
  refine Submodule.span_le.2 ?_ (T.polynomial.d_mem_idealSubmodule_of_variableCoeffs_mem
    T.differential T.exact_positive T.boundaryIdeal_eq_maximalIdeal
    (variableCoeffs_mem_maximalIdeal hmin) a)
  rintro _ ⟨p, hp, b, rfl⟩
  obtain ⟨r, rfl⟩ := MvPolynomial.C_surjective PEmpty.{u + 1} p
  have hr : r ∈ maximalIdeal R := by
    rw [← ker_eq_maximalIdeal φ, RingHom.mem_ker] at hp
    rw [← residue_eq_zero_iff]
    exact (φ.commutes r).symm.trans hp
  have : T.coefficient (MvPolynomial.C r) * b = r • b := by
    rw [Algebra.smul_def]
    exact congrArg (· * b) (T.coefficient.commutes r)
  rw [SetLike.mem_coe, this]
  exact Submodule.smul_mem_smul hr trivial

/-- The differentials of the complex have image in `𝔪` times the next term, for a Tate resolution of
the residue field with minimal complex of Γ-indecomposables. -/
theorem range_differentialAt_le_smul_top
    (hmin : ∀ i j, φ (T.polynomial.variableCoeffs
      (T.differential (T.polynomial.generator j)) i) = 0) (n : ℕ) :
    LinearMap.range (T.differentialAt n) ≤ maximalIdeal R • (⊤ : Submodule R (T.grade n)) := by
  rintro _ ⟨x, rfl⟩
  let f : T.A →ₗ[R] T.grade n :=
    (DirectSum.component R ℕ (fun i ↦ T.grade i) n).comp
      (DirectSum.decomposeLinearEquiv T.grade).toLinearMap
  have hf : f (T.differential x) = T.differentialAt n x := by
    have hx : T.differential x ∈ T.grade n :=
      IsDifferentialGradedAlgebra.d_mem (𝒜 := T.grade) x.2
    exact Subtype.ext (DirectSum.decompose_of_mem_same T.grade hx)
  have h := Submodule.mem_map_of_mem (f := f) (T.differential_mem_maximalIdeal_smul_top hmin x)
  rw [hf, Submodule.map_smul''] at h
  exact Submodule.smul_mono le_rfl le_top h

/-- The rank of the homogeneous piece of degree `n` of a Tate resolution is the number of normal
Γ-monomials of degree `n`. -/
theorem finrank_grade [∀ i, Finite (T.polynomial.indices i)] (n : ℕ) :
    Module.finrank R (T.grade n) = Nat.card (T.polynomial.Monomials n) := by
  let _ : LinearOrder T.polynomial.Variable := IsWellOrder.linearOrder WellOrderingRel
  have := T.polynomial.finite_monomials n
  have := Fintype.ofFinite (T.polynomial.Monomials n)
  rw [← (T.polynomial.gradeEquiv n).finrank_eq, Module.finrank_finsupp,
    (MvPolynomial.isEmptyAlgEquiv R PEmpty.{u + 1}).toLinearEquiv.finrank_eq, Module.finrank_self,
    mul_one, Nat.card_eq_fintype_card]

/-- The `n`-th Betti number of the residue field is the rank of the piece of degree `n`, for a Tate
resolution of the residue field with minimal complex of Γ-indecomposables. -/
theorem bettiNumber_residueField_eq_finrank_grade
    (hmin : ∀ i j, φ (T.polynomial.variableCoeffs
      (T.differential (T.polynomial.generator j)) i) = 0)
    [∀ i, Finite (T.polynomial.indices i)] (n : ℕ) :
    bettiNumber R (ResidueField R) n = Module.finrank R (T.grade n) := by
  have hφ := surjective_residueField φ
  have hfree : Module.Free R ((T.projectiveResolution hφ).complex.X n) := T.free n
  have hfin : Module.Finite R ((T.projectiveResolution hφ).complex.X n) :=
    T.polynomial.finite_grade n
  refine bettiNumber_eq_finrank_of_range_le_smul_top (T.projectiveResolution hφ) (fun n ↦ ?_) n
  rw [show (T.projectiveResolution hφ).complex.d (n + 1) n = _ from T.complex_d n]
  exact T.range_differentialAt_le_smul_top hmin n

/-- The `n`-th Betti number of the residue field is the number of normal Γ-monomials of degree `n`,
for a Tate resolution of the residue field with minimal complex of Γ-indecomposables ([Avr98,
Theorem 7.1.3], proof). -/
theorem bettiNumber_residueField_eq_card_monomials
    (hmin : ∀ i j, φ (T.polynomial.variableCoeffs
      (T.differential (T.polynomial.generator j)) i) = 0)
    [∀ i, Finite (T.polynomial.indices i)] (n : ℕ) :
    bettiNumber R (ResidueField R) n = Nat.card (T.polynomial.Monomials n) :=
  (T.bettiNumber_residueField_eq_finrank_grade hmin n).trans (T.finrank_grade n)

/-- If the Betti numbers of the residue field are at most $c(n+1)^{d-1}$, there are at most `d`
variables of even degree, for a Tate resolution of the residue field with minimal complex of
Γ-indecomposables ([Gul80, Theorem 2.3]).  Here `d = D + 1`. -/
theorem finite_even_and_card_le
    (hmin : ∀ i j, φ (T.polynomial.variableCoeffs
      (T.differential (T.polynomial.generator j)) i) = 0)
    [∀ i, Finite (T.polynomial.indices i)] {c D : ℕ}
    (h : ∀ n, bettiNumber R (ResidueField R) n ≤ c * (n + 1) ^ D) :
    Finite {i : T.polynomial.Variable // Even (T.polynomial.varDegree i)} ∧
      Nat.card {i : T.polynomial.Variable // Even (T.polynomial.varDegree i)} ≤ D + 1 := by
  refine finite_and_card_le_of_forall_ncard_weight_le (c := c)
    (fun i : {i : T.polynomial.Variable // Even (T.polynomial.varDegree i)} ↦
      T.polynomial.varDegree_pos i.1) fun s n ↦ ?_
  refine (T.polynomial.ncard_weight_eq_le_card_monomials s n).trans ?_
  rw [← T.bettiNumber_residueField_eq_card_monomials hmin n]
  exact h n

/-- If the Betti numbers of the residue field of a Noetherian local ring have polynomial growth,
there are finitely many variables, for a Tate resolution of the residue field with minimal complex
of Γ-indecomposables ([Gul80, Theorem 2.3]). -/
theorem finite_variable_of_hasPolynomialGrowth [IsNoetherianRing R]
    (hmin : ∀ i j, φ (T.polynomial.variableCoeffs
      (T.differential (T.polynomial.generator j)) i) = 0)
    [∀ i, Finite (T.polynomial.indices i)]
    (h : HasPolynomialGrowth (bettiNumber R (ResidueField R))) :
    Finite T.polynomial.Variable :=
  T.polynomial.finite_variable_of_finite_even T.differential T.exact_positive
    T.boundaryIdeal_eq_maximalIdeal (variableCoeffs_mem_maximalIdeal hmin)
    T.polynomial.finite_setOf_varDegree_eq
    (T.finite_even_and_card_le hmin h.choose_spec.choose_spec).1

end Resolution
end DividedPowers.TateResolution
