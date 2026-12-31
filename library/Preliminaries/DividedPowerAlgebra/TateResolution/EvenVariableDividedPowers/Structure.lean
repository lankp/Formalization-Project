/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/EvenVariableDividedPowers/Structure.lean,
StacksFrontier/RingTheory/DividedPowers/TateResolution/EvenVariableDividedPowers/Transport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; the two files as one; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.EvenPolynomial
import all Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.Basic
import all Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.EvenPolynomial

/-!
# The divided power structure of the algebra with an even variable

Let $A$ be strictly graded-commutative with divided powers $\gamma$ on its positive even part, and
$T$ of even degree $d > 0$. Then $A\langle T \rangle$ has divided powers extending $\gamma$ with
$\gamma_n(T^{(i)}) = \frac{(ni)!}{n! (i!)^n} T^{(ni)}$.

## Main definitions

* `DividedPowers.TateResolution.evenVariableDividedPowerStructure`: the divided powers of
  $A\langle T \rangle$.

## Main results

* `DividedPowers.TateResolution.dpow_coeffEmbedding`: they extend $\gamma$.
* `DividedPowers.TateResolution.dpow_monomial_one`: the divided powers of $T^{(i)}$.

## References

* [Stacks Project, Tag 07H5](https://stacks.math.columbia.edu/tag/07H5)
* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

section Structure

open scoped BigOperators

variable {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]

open EvenVariableAlgebra

private noncomputable def evenExtensionDividedPowers (d : ℕ)
    [Fact (Even d)] (hd : 0 < d) (γ : DividedPowerStructure 𝒜) :
    DividedPowers (positiveEvenIdeal (EvenVariableAlgebra.grade 𝒜 d)) :=
  DividedPowers.ofRingEquiv (evenDPAPositiveIdeal_map_eq d hd)
    (canonicalEvenPolynomialDividedPowers γ)

private theorem evenPolynomialDPARingEquiv_symm_algebraMap (B : Type*)
    [CommRing B] (b : B) :
    (evenPolynomialDPARingEquiv B).symm
      (algebraMap B (DividedPowerAlgebra B (Unit →₀ B)) b) =
    EvenVariableAlgebra.monomial 0 b := by
  have hmap : evenPolynomialDPARingEquiv B
      (EvenVariableAlgebra.monomial 0 b) =
      algebraMap B (DividedPowerAlgebra B (Unit →₀ B)) b := by
    simpa [evenPolynomialDPARingEquiv, DividedPowerAlgebra.dp_zero] using
      evenPolynomialDPAEquiv_monomial B 0 b
  have := congrArg (evenPolynomialDPARingEquiv B).symm hmap
  simpa using this.symm

private theorem evenPolynomialDPARingEquiv_symm_dp (B : Type*) [CommRing B]
    (n : ℕ) :
    (evenPolynomialDPARingEquiv B).symm
      (DividedPowerAlgebra.dp B n (Finsupp.single () (1 : B))) =
        EvenVariableAlgebra.monomial n (1 : B) := by
  have hmap : evenPolynomialDPARingEquiv B
      (EvenVariableAlgebra.monomial n (1 : B)) =
      DividedPowerAlgebra.dp B n (Finsupp.single () (1 : B)) := by
    change evenPolynomialDPAEquiv B _ = _
    exact evenPolynomialDPAEquiv_basis B n
  have := congrArg (evenPolynomialDPARingEquiv B).symm hmap
  simpa using this.symm

private theorem evenDPAToExtension_algebraMap (d : ℕ) [Fact (Even d)]
    (b : evenSubalgebra 𝒜) :
    evenDPAToExtensionEquiv (𝒜 := 𝒜) d
      (algebraMap (evenSubalgebra 𝒜)
        (DividedPowerAlgebra (evenSubalgebra 𝒜)
          (Unit →₀ evenSubalgebra 𝒜)) b) =
      ⟨coeffEmbedding (b : A), by
        exact evenPolynomial_monomial_mem_evenPart d 0 b.property⟩ := by
  apply Subtype.ext
  let p : EvenVariableAlgebra (evenSubalgebra 𝒜) :=
    (evenPolynomialDPARingEquiv (evenSubalgebra 𝒜)).symm
      (algebraMap (evenSubalgebra 𝒜)
        (DividedPowerAlgebra (evenSubalgebra 𝒜)
          (Unit →₀ evenSubalgebra 𝒜)) b)
  change ((evenPolynomialToEvenSubalgebraEquiv d p :
    evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d)) :
    EvenVariableAlgebra A) = coeffEmbedding (b : A)
  rw [show p = EvenVariableAlgebra.monomial 0 b from
    evenPolynomialDPARingEquiv_symm_algebraMap (evenSubalgebra 𝒜) b]
  apply EvenVariableAlgebra.ext
  ext i
  rw [evenPolynomialToEvenSubalgebraEquiv_apply]
  rw [evenPolynomialToEvenSubalgebra_coeff]
  by_cases hi : i = 0 <;> simp [EvenVariableAlgebra.coeffEmbedding, hi]

private theorem evenDPAToExtension_dp_monomial (d : ℕ) [Fact (Even d)]
    (n : ℕ) :
    evenDPAToExtensionEquiv (𝒜 := 𝒜) d
      (DividedPowerAlgebra.dp (evenSubalgebra 𝒜) n
        (Finsupp.single () (1 : evenSubalgebra 𝒜))) =
      ⟨EvenVariableAlgebra.monomial n (1 : A), by
        exact evenPolynomial_monomial_mem_evenPart d n
          (Submodule.mem_iSup_of_mem 0 (by simpa using SetLike.one_mem_graded 𝒜))⟩ := by
  apply Subtype.ext
  let p : EvenVariableAlgebra (evenSubalgebra 𝒜) :=
    (evenPolynomialDPARingEquiv (evenSubalgebra 𝒜)).symm
      (DividedPowerAlgebra.dp (evenSubalgebra 𝒜) n
        (Finsupp.single () (1 : evenSubalgebra 𝒜)))
  change ((evenPolynomialToEvenSubalgebraEquiv d p :
    evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d)) :
    EvenVariableAlgebra A) = EvenVariableAlgebra.monomial n (1 : A)
  rw [show p = EvenVariableAlgebra.monomial n (1 : evenSubalgebra 𝒜) from
    evenPolynomialDPARingEquiv_symm_dp (evenSubalgebra 𝒜) n]
  apply EvenVariableAlgebra.ext
  ext i
  rw [evenPolynomialToEvenSubalgebraEquiv_apply,
    evenPolynomialToEvenSubalgebra_coeff]
  by_cases hi : i = n <;> simp [EvenVariableAlgebra.monomial, hi]

private theorem evenExtensionDividedPowers_dpow_algebraMap
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) (n : ℕ)
    (b : evenSubalgebra 𝒜) (hb : b ∈ positiveEvenIdeal 𝒜) :
    (evenExtensionDividedPowers d hd γ).dpow n
        (evenDPAToExtensionEquiv (𝒜 := 𝒜) d
          (algebraMap (evenSubalgebra 𝒜)
            (DividedPowerAlgebra (evenSubalgebra 𝒜)
              (Unit →₀ evenSubalgebra 𝒜)) b)) =
      evenDPAToExtensionEquiv (𝒜 := 𝒜) d
        (algebraMap (evenSubalgebra 𝒜)
          (DividedPowerAlgebra (evenSubalgebra 𝒜)
            (Unit →₀ evenSubalgebra 𝒜))
          ((baseDividedPowers γ).dpow n b)) := by
  rw [evenExtensionDividedPowers, DividedPowers.ofRingEquiv_dpow_apply]
  have hcoeff :=
    (dividedPowerPolynomialCoefficient_isDPMorphism
      (coefficientDividedPowerRing γ) Unit).dpow_comp
      (n := n) (a := b) hb
  exact congrArg (evenDPAToExtensionEquiv (𝒜 := 𝒜) d)
    hcoeff

private noncomputable def evenExtensionDpow
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) (n : ℕ) (x : EvenVariableAlgebra A) :
    EvenVariableAlgebra A := by
  classical
  by_cases hx : x ∈ positiveEvenPart (EvenVariableAlgebra.grade 𝒜 d)
  · exact (((evenExtensionDividedPowers d hd γ).dpow n
      ⟨x, positiveEvenPart_le_evenPart _ hx⟩ :
        evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d)) :
      EvenVariableAlgebra A)
  · exact 0

private theorem evenExtensionDpow_of_mem
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) (n : ℕ) {x : EvenVariableAlgebra A}
    (hx : x ∈ positiveEvenPart (EvenVariableAlgebra.grade 𝒜 d)) :
    evenExtensionDpow d hd γ n x =
      (((evenExtensionDividedPowers d hd γ).dpow n
        ⟨x, positiveEvenPart_le_evenPart _ hx⟩ :
          evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d)) :
        EvenVariableAlgebra A) := by
  simp [evenExtensionDpow, hx]

private theorem evenExtensionDpow_coeffEmbedding
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) (n : ℕ) {x : A}
    (hx : x ∈ positiveEvenPart 𝒜) :
    evenExtensionDpow d hd γ n (coeffEmbedding x) =
      coeffEmbedding (γ.dpow n x) := by
  let b : evenSubalgebra 𝒜 := ⟨x, positiveEvenPart_le_evenPart 𝒜 hx⟩
  have hx' : coeffEmbedding x ∈
      positiveEvenPart (EvenVariableAlgebra.grade 𝒜 d) := by
    simpa [coeffEmbedding_apply] using
      evenPolynomial_monomial_mem_positiveEvenPart d hd 0
        (positiveEvenPart_le_evenPart 𝒜 hx) (fun _ ↦ hx)
  rw [evenExtensionDpow_of_mem d hd γ n hx']
  let z : evenSubalgebra (EvenVariableAlgebra.grade 𝒜 d) :=
    ⟨coeffEmbedding x, positiveEvenPart_le_evenPart _ hx'⟩
  have hz : z = evenDPAToExtensionEquiv (𝒜 := 𝒜) d
      (algebraMap (evenSubalgebra 𝒜)
        (DividedPowerAlgebra (evenSubalgebra 𝒜)
          (Unit →₀ evenSubalgebra 𝒜)) b) := by
    simpa [z, b] using (evenDPAToExtension_algebraMap d b).symm
  change ((evenExtensionDividedPowers d hd γ).dpow n z :
    EvenVariableAlgebra A) = _
  rw [hz, evenExtensionDividedPowers_dpow_algebraMap d hd γ n b hx,
    evenDPAToExtension_algebraMap]
  rfl

private theorem evenExtensionDpow_index_zero (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) {x : EvenVariableAlgebra A}
    (hx : x ∈ positiveEvenPart (grade 𝒜 d)) : evenExtensionDpow d hd γ 0 x = 1 :=
  (evenExtensionDpow_of_mem d hd γ 0 hx).trans (congrArg Subtype.val
    ((evenExtensionDividedPowers d hd γ).dpow_zero
      (x := ⟨x, positiveEvenPart_le_evenPart _ hx⟩) hx))

private theorem evenExtensionDpow_zero (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) {n : ℕ} (hn : n ≠ 0) : evenExtensionDpow d hd γ n 0 = 0 := by
  rw [evenExtensionDpow_of_mem d hd γ n (Submodule.zero_mem _)]
  exact congrArg Subtype.val ((evenExtensionDividedPowers d hd γ).dpow_eval_zero hn)

private theorem evenExtensionDpow_add (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) (n : ℕ) {x y : EvenVariableAlgebra A}
    (hx : x ∈ positiveEvenPart (grade 𝒜 d)) (hy : y ∈ positiveEvenPart (grade 𝒜 d)) :
    evenExtensionDpow d hd γ n (x + y) = ∑ ij ∈ Finset.antidiagonal n,
      evenExtensionDpow d hd γ ij.1 x * evenExtensionDpow d hd γ ij.2 y := by
  rw [evenExtensionDpow_of_mem d hd γ n ((positiveEvenPart _).add_mem hx hy)]
  simp only [evenExtensionDpow_of_mem d hd γ _ hx, evenExtensionDpow_of_mem d hd γ _ hy]
  refine (congrArg Subtype.val ((evenExtensionDividedPowers d hd γ).dpow_add
    (x := ⟨x, positiveEvenPart_le_evenPart _ hx⟩)
    (y := ⟨y, positiveEvenPart_le_evenPart _ hy⟩) hx hy)).trans ?_
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]

private theorem evenExtensionDpow_mul (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) (n : ℕ) {x y : EvenVariableAlgebra A}
    (hx : x ∈ evenPart (grade 𝒜 d)) (hy : y ∈ positiveEvenPart (grade 𝒜 d)) :
    evenExtensionDpow d hd γ n (x * y) = x ^ n * evenExtensionDpow d hd γ n y := by
  rw [evenExtensionDpow_of_mem d hd γ n (evenPart_mul_positiveEvenPart _ hx hy),
    evenExtensionDpow_of_mem d hd γ n hy]
  exact congrArg Subtype.val ((evenExtensionDividedPowers d hd γ).dpow_mul
    (a := ⟨x, hx⟩) (x := ⟨y, positiveEvenPart_le_evenPart _ hy⟩) hy)

private theorem uniformBell_eq_dividedPowerMonomialCoefficient (n : ℕ) {i : ℕ} (hi : i ≠ 0) :
    Nat.uniformBell n i = dividedPowerMonomialCoefficient n i := by
  rw [Nat.uniformBell_eq_div n hi, dividedPowerMonomialCoefficient, mul_comm n.factorial]

private theorem canonicalEvenPolynomialDividedPowers_dpow_dp (γ : DividedPowerStructure 𝒜)
    (n : ℕ) {i : ℕ} (hi : i ≠ 0) :
    (canonicalEvenPolynomialDividedPowers γ).dpow n
        (dividedPowerPolynomialVariableMonomial (evenSubalgebra 𝒜) () i) =
      Nat.uniformBell n i *
        dividedPowerPolynomialVariableMonomial (evenSubalgebra 𝒜) () (n * i) := by
  have hmem : dividedPowerPolynomialVariable (evenSubalgebra 𝒜) () ∈
      dividedPowerPolynomialIdeal (positiveEvenIdeal 𝒜) Unit :=
    Submodule.mem_sup_right (variable_mem_positiveIdeal _ ())
  have h := (canonicalEvenPolynomialDividedPowers γ).dpow_comp (m := n) hi hmem
  simp only [canonicalEvenPolynomialDividedPowers] at h
  rwa [dividedPowerPolynomialDividedPowers_dpow_variable,
    dividedPowerPolynomialDividedPowers_dpow_variable] at h

omit [IsStrictlyGradedComm 𝒜] in
private theorem monomial_one_mem_positiveEvenPart (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    {i : ℕ} (hi : 0 < i) : monomial i (1 : A) ∈ positiveEvenPart (grade 𝒜 d) :=
  evenPolynomial_monomial_mem_positiveEvenPart d hd i (one_mem_evenPart 𝒜)
    fun h ↦ absurd h hi.ne'

private theorem evenExtensionDpow_monomial_one
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) (n i : ℕ) (hi : 0 < i) :
    evenExtensionDpow d hd γ n (monomial i (1 : A)) =
      monomial (n * i) (dividedPowerMonomialCoefficient n i • (1 : A)) := by
  have hz : (⟨monomial i (1 : A), positiveEvenPart_le_evenPart _
      (monomial_one_mem_positiveEvenPart d hd hi)⟩ : evenSubalgebra (grade 𝒜 d)) =
      evenDPAToExtensionEquiv (𝒜 := 𝒜) d (dividedPowerPolynomialVariableMonomial _ () i) :=
    (evenDPAToExtension_dp_monomial d i).symm
  rw [evenExtensionDpow_of_mem d hd γ n (monomial_one_mem_positiveEvenPart d hd hi), hz,
    evenExtensionDividedPowers, DividedPowers.ofRingEquiv_dpow_apply,
    canonicalEvenPolynomialDividedPowers_dpow_dp γ n hi.ne', map_mul, map_natCast,
    dividedPowerPolynomialVariableMonomial, evenDPAToExtension_dp_monomial,
    uniformBell_eq_dividedPowerMonomialCoefficient n hi.ne',
    ← nsmul_eq_mul]
  exact (map_nsmul (monomialLinearMap (R := ℤ) (n * i)) _ (1 : A)).symm

private theorem evenExtensionDpow_monomial
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) (n i : ℕ) (hi : 0 < i)
    {a : A} (ha : a ∈ evenPart 𝒜) :
    evenExtensionDpow d hd γ n (monomial i a) =
      monomial (n * i) (dividedPowerMonomialCoefficient n i • a ^ n) := by
  have hmul : monomial i a = coeffEmbedding a * monomial i (1 : A) := by simp
  rw [hmul, evenExtensionDpow_mul d hd γ n
    (x := coeffEmbedding a) (evenPolynomial_monomial_mem_evenPart d 0 ha)
    (monomial_one_mem_positiveEvenPart d hd hi), evenExtensionDpow_monomial_one d hd γ n i hi,
    ← map_pow]
  simp [(Nat.cast_commute _ (a ^ n)).eq]

private theorem evenExtensionDpow_zero_mem_grade
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) (n k : ℕ) :
    evenExtensionDpow d hd γ n 0 ∈ grade 𝒜 d (2 * n * k) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [evenExtensionDpow_index_zero d hd γ (Submodule.zero_mem _)]
    simpa using SetLike.one_mem_graded (grade 𝒜 d)
  · rw [evenExtensionDpow_zero d hd γ hn]
    exact Submodule.zero_mem _

private theorem evenExtensionDpow_monomial_mem_grade
    (d : ℕ) [Fact (Even d)] (hd : 0 < d) (γ : DividedPowerStructure 𝒜) {k i : ℕ}
    (hk : 0 < k) (hid : i * d ≤ 2 * k) {a : A} (ha : a ∈ 𝒜 (2 * k - i * d)) (n : ℕ) :
    evenExtensionDpow d hd γ n (monomial i a) ∈ grade 𝒜 d (2 * n * k) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [zero_mul, Nat.sub_zero] at ha
    have hapos : a ∈ positiveEvenPart 𝒜 := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact Submodule.mem_iSup_of_mem l ha
    rw [← coeffEmbedding_apply, evenExtensionDpow_coeffEmbedding d hd γ n hapos,
      coeffEmbedding_mem_grade_iff]
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [γ.dpow_zero hapos] using SetLike.one_mem_graded 𝒜
    · exact γ.dpow_mem_grade hn hapos ha
  · obtain ⟨q, hq⟩ := Fact.out (p := Even d)
    have haEven : a ∈ evenPart 𝒜 := by
      refine Submodule.mem_iSup_of_mem (k - i * q) ?_
      rwa [show 2 * (k - i * q) = 2 * k - i * d by rw [hq, mul_add]; lia]
    have hdegree : 2 * n * k = n * (2 * k - i * d) + n * i * d := by
      rw [mul_assoc n i, ← mul_add, Nat.sub_add_cancel hid]
      ring
    rw [evenExtensionDpow_monomial d hd γ n i hi haEven, hdegree]
    exact monomial_mem_grade 𝒜 d (n * i) _
      ((𝒜 _).nsmul_mem (by simpa using SetLike.pow_mem_graded n ha) _)

private theorem evenExtensionDpow_mem_grade
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) {n k : ℕ} {x : EvenVariableAlgebra A}
    (hxpos : x ∈ positiveEvenPart (grade 𝒜 d))
    (hxgrade : x ∈ grade 𝒜 d (2 * k)) :
    evenExtensionDpow d hd γ n x ∈ grade 𝒜 d (2 * n * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [positiveEvenPart_inter_grade_zero_eq_zero _ x hxpos hxgrade]
    exact evenExtensionDpow_zero_mem_grade d hd γ n 0
  have hle : grade 𝒜 d (2 * k) ≤ positiveEvenPart (grade 𝒜 d) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact le_iSup (fun l ↦ grade 𝒜 d (2 * (l + 1))) l
  refine homogeneous_induction_on (P := fun z ↦ ∀ n : ℕ,
    evenExtensionDpow d hd γ n z ∈ grade 𝒜 d (2 * n * k)) hxgrade
    (fun n ↦ evenExtensionDpow_zero_mem_grade d hd γ n k)
    (fun i a hid ha n ↦ evenExtensionDpow_monomial_mem_grade d hd γ hk hid ha n) ?_ n
  intro y z hy hz ihy ihz n
  rw [evenExtensionDpow_add d hd γ n (hle hy) (hle hz)]
  refine Submodule.sum_mem _ fun ij hij ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hij, mul_add, add_mul]
  exact SetLike.mul_mem_graded (ihy ij.1) (ihz ij.2)

private theorem extensionOddProduct_mem
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    {d e : ℕ} {x y : A}
    (hx : x ∈ 𝒜 (2 * d + 1)) (hy : y ∈ 𝒜 (2 * e + 1)) :
    x * y ∈ positiveEvenPart 𝒜 := by
  have hdegree : (2 * d + 1) + (2 * e + 1) = 2 * (d + e + 1) := by lia
  exact Submodule.mem_iSup_of_mem (d + e) (hdegree ▸ SetLike.mul_mem_graded hx hy)

private theorem dividedPowers_dpow_add_eq_zero_of_mul_eq_zero
    {B : Type*} [CommRing B] {I : Ideal B} (D : DividedPowers I)
    {a b : B} (ha : a ∈ I) (hb : b ∈ I)
    (hpa : ∀ n : ℕ, 1 < n → D.dpow n a = 0)
    (hpb : ∀ n : ℕ, 1 < n → D.dpow n b = 0)
    (hab : a * b = 0) (n : ℕ) (hn : 1 < n) :
    D.dpow n (a + b) = 0 := by
  rw [D.dpow_add ha hb]
  apply Finset.sum_eq_zero
  intro ij hij
  have hsum := Finset.mem_antidiagonal.mp hij
  by_cases hi : ij.1 = 0
  · have hj : 1 < ij.2 := by lia
    simp [hi, D.dpow_zero ha, hpb ij.2 hj]
  by_cases hj : ij.2 = 0
  · have hi' : 1 < ij.1 := by lia
    simp [hj, D.dpow_zero hb, hpa ij.1 hi']
  by_cases hi' : ij.1 = 1
  · by_cases hj' : ij.2 = 1
    · simp [hi', hj', D.dpow_one ha, D.dpow_one hb, hab]
    · have hj'' : 1 < ij.2 := by lia
      simp [hpb ij.2 hj'']
  · have hi'' : 1 < ij.1 := by lia
    simp [hpa ij.1 hi'']

omit [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜] in
private theorem extensionOddCoeff_mem
    (d : ℕ) [Fact (Even d)] (k i : ℕ) {a : A}
    (hid : i * d ≤ 2 * k + 1)
    (ha : a ∈ 𝒜 (2 * k + 1 - i * d)) :
    ∃ q : ℕ, d = 2 * q ∧ a ∈ 𝒜 (2 * (k - i * q) + 1) := by
  rcases Fact.out (p := Even d) with ⟨q, hq⟩
  have hq' : d = 2 * q := by lia
  refine ⟨q, hq', ?_⟩
  have hidEven : i * d = 2 * (i * q) := by rw [hq]; ring
  have hid' : i * d ≤ 2 * k := by lia
  have hdegree : 2 * k + 1 - i * d = 2 * (k - i * q) + 1 := by lia
  rw [← hdegree]
  exact ha

private theorem evenExtensionDpow_odd_monomial_product
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜)
    {r s i j n : ℕ} (hn : 1 < n) {a b : A}
    (ha : a ∈ 𝒜 (2 * r + 1)) (hb : b ∈ 𝒜 (2 * s + 1)) :
    evenExtensionDpow d hd γ n (monomial i a * monomial j b) = 0 := by
  have habPos : a * b ∈ positiveEvenPart 𝒜 := extensionOddProduct_mem 𝒜 ha hb
  rcases Nat.eq_zero_or_pos (i + j) with hij | hij
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hij
    rw [← coeffEmbedding_apply, ← coeffEmbedding_apply, ← map_mul,
      evenExtensionDpow_coeffEmbedding d hd γ n habPos, γ.dpow_mul_odd hn ha hb, map_zero]
  · have hpow : (a * b) ^ n = 0 :=
      pow_eq_zero_of_le hn ((pow_two (a * b)).trans (odd_mul_mul_same_left ha hb b))
    rw [monomial_mul_monomial, evenExtensionDpow_monomial d hd γ n (i + j) hij
      ((evenPart 𝒜).nsmul_mem (positiveEvenPart_le_evenPart 𝒜 habPos) _), smul_pow, hpow]
    simp

private theorem evenExtensionDpow_add_zero_of_products
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜)
    {u v : EvenVariableAlgebra A}
    (hu : u ∈ positiveEvenPart (grade 𝒜 d)) (hv : v ∈ positiveEvenPart (grade 𝒜 d))
    (hpu : ∀ n : ℕ, 1 < n → evenExtensionDpow d hd γ n u = 0)
    (hpv : ∀ n : ℕ, 1 < n → evenExtensionDpow d hd γ n v = 0)
    (huv : u * v = 0) (n : ℕ) (hn : 1 < n) :
    evenExtensionDpow d hd γ n (u + v) = 0 := by
  rw [evenExtensionDpow_of_mem d hd γ n ((positiveEvenPart _).add_mem hu hv)]
  exact congrArg Subtype.val (dividedPowers_dpow_add_eq_zero_of_mul_eq_zero
    (evenExtensionDividedPowers d hd γ) (a := ⟨u, positiveEvenPart_le_evenPart _ hu⟩)
    (b := ⟨v, positiveEvenPart_le_evenPart _ hv⟩) hu hv
    (fun m hm ↦ Subtype.ext ((evenExtensionDpow_of_mem d hd γ m hu).symm.trans (hpu m hm)))
    (fun m hm ↦ Subtype.ext ((evenExtensionDpow_of_mem d hd γ m hv).symm.trans (hpv m hm)))
    (Subtype.ext huv) n hn)

private theorem evenExtensionDpow_oddProduct_right_span
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜)
    {r s i : ℕ} {a : A} (ha : a ∈ 𝒜 (2 * r + 1))
    {y : EvenVariableAlgebra A} (hy : y ∈ grade 𝒜 d (2 * s + 1)) :
    ∀ n : ℕ, 1 < n → evenExtensionDpow d hd γ n (monomial i a * y) = 0 := by
  refine homogeneous_induction_on (P := fun z ↦ ∀ n : ℕ, 1 < n →
    evenExtensionDpow d hd γ n (monomial i a * z) = 0) hy ?_ ?_ ?_
  · intro n hn
    rw [mul_zero, evenExtensionDpow_zero d hd γ (Nat.ne_zero_of_lt hn)]
  · intro j b hj hb n hn
    obtain ⟨q, hq, hbOdd⟩ := extensionOddCoeff_mem d s j hj hb
    exact evenExtensionDpow_odd_monomial_product d hd γ hn ha hbOdd
  · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂ n hn
    obtain ⟨q, hq⟩ := Fact.out (p := Even d)
    have hmono : monomial i a ∈ grade 𝒜 d (2 * (r + i * q) + 1) := by
      rw [show 2 * (r + i * q) + 1 = 2 * r + 1 + i * d by rw [hq]; ring]
      exact monomial_mem_grade 𝒜 d i (2 * r + 1) ha
    rw [mul_add]
    exact evenExtensionDpow_add_zero_of_products d hd γ (extensionOddProduct_mem _ hmono hy₁)
      (extensionOddProduct_mem _ hmono hy₂) ih₁ ih₂ (odd_mul_mul_same_left hmono hy₁ y₂) n hn

private theorem evenExtensionDpow_oddProduct_zero
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜)
    {r s : ℕ} {x y : EvenVariableAlgebra A}
    (hx : x ∈ grade 𝒜 d (2 * r + 1)) (hy : y ∈ grade 𝒜 d (2 * s + 1)) :
    ∀ n : ℕ, 1 < n → evenExtensionDpow d hd γ n (x * y) = 0 := by
  refine homogeneous_induction_on (P := fun z ↦ ∀ n : ℕ, 1 < n →
    evenExtensionDpow d hd γ n (z * y) = 0) hx ?_ ?_ ?_
  · intro m hm
    rw [zero_mul, evenExtensionDpow_zero d hd γ (Nat.ne_zero_of_lt hm)]
  · intro i a hi ha
    obtain ⟨q, hq, haOdd⟩ := extensionOddCoeff_mem d r i hi ha
    exact evenExtensionDpow_oddProduct_right_span d hd γ haOdd hy
  · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂ m hm
    rw [add_mul]
    exact evenExtensionDpow_add_zero_of_products d hd γ (extensionOddProduct_mem _ hx₁ hy)
      (extensionOddProduct_mem _ hx₂ hy) ih₁ ih₂ (odd_mul_mul_same_right x₁ hy hx₂) m hm

private theorem evenExtensionDpow_mem (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) {n : ℕ} (hn : n ≠ 0) {x : EvenVariableAlgebra A}
    (hx : x ∈ positiveEvenPart (grade 𝒜 d)) :
    evenExtensionDpow d hd γ n x ∈ positiveEvenPart (grade 𝒜 d) := by
  rw [evenExtensionDpow_of_mem d hd γ n hx]
  exact (evenExtensionDividedPowers d hd γ).dpow_mem hn hx

private theorem evenExtensionDpow_dpow (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) {m n : ℕ} (hm : m ≠ 0) {x : EvenVariableAlgebra A}
    (hx : x ∈ positiveEvenPart (grade 𝒜 d)) :
    evenExtensionDpow d hd γ n (evenExtensionDpow d hd γ m x) =
      dividedPowerMonomialCoefficient n m * evenExtensionDpow d hd γ (n * m) x := by
  rw [evenExtensionDpow_of_mem d hd γ n (evenExtensionDpow_mem d hd γ hm hx),
    evenExtensionDpow_of_mem d hd γ (n * m) hx,
    ← uniformBell_eq_dividedPowerMonomialCoefficient n hm]
  simp only [evenExtensionDpow_of_mem d hd γ m hx]
  exact congrArg Subtype.val ((evenExtensionDividedPowers d hd γ).dpow_comp
    (x := ⟨x, positiveEvenPart_le_evenPart _ hx⟩) hm hx)

/-- The divided powers of $A\langle T \rangle$ for a variable $T$ of positive even degree. -/
@[no_expose, stacks 09PI "even_variable_divided_powers"]
noncomputable def evenVariableDividedPowerStructure
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) :
    DividedPowerStructure (EvenVariableAlgebra.grade 𝒜 d) where
  dpow := evenExtensionDpow d hd γ
  dpow_null hx := by simp [evenExtensionDpow, hx]
  dpow_zero hx := evenExtensionDpow_index_zero d hd γ hx
  dpow_one {x} hx := (evenExtensionDpow_of_mem d hd γ 1 hx).trans
    (congrArg Subtype.val ((evenExtensionDividedPowers d hd γ).dpow_one
      (x := ⟨x, positiveEvenPart_le_evenPart _ hx⟩) hx))
  dpow_mem hn hx := evenExtensionDpow_mem d hd γ hn hx
  dpow_mem_grade _ hx hxgrade := evenExtensionDpow_mem_grade d hd γ hx hxgrade
  dpow_mul {m n x} hx := by
    simp only [evenExtensionDpow_of_mem d hd γ _ hx]
    exact congrArg Subtype.val ((evenExtensionDividedPowers d hd γ).mul_dpow
      (x := ⟨x, positiveEvenPart_le_evenPart _ hx⟩) hx)
  dpow_mul_even {n _ _} _ hx hy := evenExtensionDpow_mul d hd γ n hx hy
  dpow_mul_odd {n _ _ _ _} hn hx hy := evenExtensionDpow_oddProduct_zero d hd γ hx hy n hn
  dpow_add {n _ _} hx hy := evenExtensionDpow_add d hd γ n hx hy
  dpow_dpow hm _ hx := evenExtensionDpow_dpow d hd γ hm hx

/-- The divided powers of $A\langle T \rangle$ extend those of $A$. -/
@[stacks 09PI "even_variable_divided_powers"]
theorem dpow_coeffEmbedding
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) (n : ℕ) {x : A}
    (hx : x ∈ positiveEvenPart 𝒜) :
    (evenVariableDividedPowerStructure d hd γ).dpow n (coeffEmbedding x) =
      coeffEmbedding (γ.dpow n x) := by
  simpa only [evenVariableDividedPowerStructure] using
    evenExtensionDpow_coeffEmbedding d hd γ n hx

/-- The divided powers $\gamma_n(T^{(i)}) = \frac{(ni)!}{n! (i!)^n} T^{(ni)}$ for $i > 0$. -/
@[stacks 09PI "even_variable_divided_powers"]
theorem dpow_monomial_one
    (d : ℕ) [Fact (Even d)] (hd : 0 < d)
    (γ : DividedPowerStructure 𝒜) (n i : ℕ) (hi : 0 < i) :
    (evenVariableDividedPowerStructure d hd γ).dpow n (monomial i (1 : A)) =
      monomial (n * i) (dividedPowerMonomialCoefficient n i • (1 : A)) := by
  simpa only [evenVariableDividedPowerStructure] using
    evenExtensionDpow_monomial_one d hd γ n i hi

end Structure

/-- The divided powers of the variable $T$ are the elements $T^{(n)}$. -/
theorem evenVariableDividedPowerStructure_dpow_monomial_one
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
    (γ : DividedPowerStructure 𝒜) (d : ℕ) [Fact (Even d)] (hd : 0 < d) (n : ℕ) :
    (evenVariableDividedPowerStructure d hd γ).dpow n
        (EvenVariableAlgebra.monomial 1 (1 : A)) = EvenVariableAlgebra.monomial n (1 : A) := by
  simpa [dividedPowerMonomialCoefficient, Nat.div_self (Nat.factorial_pos n)] using
    dpow_monomial_one d hd γ n 1 (by lia)

end DividedPowers.TateResolution
