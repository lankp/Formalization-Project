/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Jacobson/Nullstellensatz.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorAlgebra.Basis
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Algebraic.LinearIndependent
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring

/-!
# The Nullstellensatz over a large field

Let `K` be a field.

## Main definitions

* `Localization.Away.invPow`: the family `n ↦ 1/fⁿ` in the localization away from `f`.

## Main results

* `exists_isField_localizationAway_and_finite_of_finiteType`: a field of finite type over a subring
  `R` is finite over a localization `R_f` that is a field.
* `Ideal.jacobson_bot_eq_bot_of_rank_lt_card`: a `K`-algebra of rank `< #K` that is a domain has
  zero Jacobson radical.
* `isJacobsonRing_of_rank_lt_card`: a `K`-algebra of rank `< #K` is a Jacobson ring.
* `Algebra.isAlgebraic_quotient_of_rank_lt_card`: its residue fields are algebraic over `K`.
* `isJacobsonRing_tensorProduct_of_card_lt`: `K ⊗[k] S` is a Jacobson ring if `#S < #K`.
* `Algebra.isAlgebraic_tensorProduct_quotient_of_card_lt`: its residue fields are algebraic over
  `K`.

## References

* [Stacks Project, Tag 00FY](https://stacks.math.columbia.edu/tag/00FY)
* [Stacks Project, Tag 046V](https://stacks.math.columbia.edu/tag/046V)
-/

@[expose] public section

/-- Powers of a nonzero element of a domain lie in the non-zero-divisors. -/
private lemma powers_le_nonZeroDivisors {R : Type*} [CommRing R] [IsDomain R]
    {r : R} (hr : r ≠ 0) :
    (Submonoid.powers r : Submonoid R) ≤ nonZeroDivisors R :=
  powers_le_nonZeroDivisors_of_noZeroDivisors hr

/-- A field of finite type over a commutative ring is algebraic over that ring. -/
theorem Algebra.IsAlgebraic.of_finiteType {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [Algebra.FiniteType R K] : Algebra.IsAlgebraic R K := by
  by_cases hRK : Function.Injective (algebraMap R K)
  · have : IsDomain R := hRK.isDomain _
    let : Algebra (FractionRing R) K := (IsFractionRing.lift hRK).toAlgebra
    have : IsScalarTower R (FractionRing R) K :=
      .of_algebraMap_eq fun a ↦ (IsFractionRing.lift_algebraMap hRK a).symm
    have : Algebra.FiniteType (FractionRing R) K := .of_restrictScalars_finiteType R _ K
    have : Module.Finite (FractionRing R) K := finite_of_finite_type_of_isJacobsonRing _ K
    exact (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing R)).mpr (.of_finite _ K)
  · exact Algebra.isAlgebraic_of_not_injective hRK

/-- If `m • x` is integral over `R` for `m ∈ M`, then `x` is integral over `M⁻¹R`. -/
theorem IsIntegral.of_smul_isLocalization {R S Rₘ : Type*} [CommRing R] [Ring S] [Algebra R S]
    (M : Submonoid R) [CommRing Rₘ] [Algebra R Rₘ] [IsLocalization M Rₘ] [Algebra Rₘ S]
    [IsScalarTower R Rₘ S] {x : S} {m : R} (hm : m ∈ M) (h : IsIntegral R (m • x)) :
    IsIntegral Rₘ x := by
  have hu : IsUnit (algebraMap R Rₘ m) := IsLocalization.map_units Rₘ ⟨m, hm⟩
  refine IsIntegral.of_mul_unit (y := algebraMap R S m) (r := ↑hu.unit⁻¹) ?_ ?_
  · rw [IsScalarTower.algebraMap_apply R Rₘ S, ← map_mul, hu.val_inv_mul, map_one]
  · rw [← Algebra.commutes, ← Algebra.smul_def]
    exact h.tower_top

/-- Let `R ⊂ K` with `K` a field and `K` of finite type over `R` as an `R`-algebra. Then there
exists `f ∈ R` such that the localization `R_f` is a field, and `K` is a finite extension of
`R_f`. -/
@[stacks 00FY]
theorem exists_isField_localizationAway_and_finite_of_finiteType (R K : Type*)
    [CommRing R] [Field K]
    [Algebra R K] (hRK : Function.Injective (algebraMap R K))
    [Algebra.FiniteType R K] :
    ∃ f : R, IsField (Localization.Away f) ∧
      ∃ (_ : Algebra (Localization.Away f) K)
        (_ : IsScalarTower R (Localization.Away f) K),
        Module.Finite (Localization.Away f) K := by
  have := hRK.isDomain _
  have : Algebra.IsAlgebraic R K := .of_finiteType
  obtain ⟨s, hs⟩ := (‹Algebra.FiniteType R K›).out
  obtain ⟨r, hr_ne, hr_int⟩ : ∃ y ≠ (0 : R), ∀ z ∈ s, IsIntegral R (y • z) :=
    Algebra.IsAlgebraic.exists_integral_multiples R s
  set Rr := Localization.Away r
  have hUnitK : IsUnit (algebraMap R K r) :=
    IsUnit.mk0 _ fun h ↦ hr_ne (hRK (h.trans (map_zero _).symm))
  let algRrK : Algebra Rr K := (IsLocalization.Away.lift (S := Rr) r hUnitK).toAlgebra
  have htower : IsScalarTower R Rr K :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq r hUnitK x).symm
  have : Algebra.IsIntegral Rr K := ⟨fun x ↦
    (hs ▸ Algebra.adjoin_le fun y hy ↦
      (hr_int y hy).of_smul_isLocalization (Submonoid.powers r) (Submonoid.mem_powers r) :
      (⊤ : Subalgebra R K) ≤ (integralClosure Rr K).restrictScalars R) Algebra.mem_top⟩
  have : Algebra.FiniteType Rr K := .of_restrictScalars_finiteType R Rr K
  have hRrK_inj : Function.Injective (algebraMap Rr K) := by
    apply IsLocalization.injective_of_map_algebraMap_zero (M := Submonoid.powers r) (S := Rr)
    intro y hy
    rw [← IsScalarTower.algebraMap_apply] at hy
    simp [hRK (hy.trans (map_zero _).symm)]
  have : IsDomain Rr :=
    IsLocalization.isDomain_localization (M := Submonoid.powers r)
      (powers_le_nonZeroDivisors hr_ne)
  exact ⟨r, (Algebra.IsIntegral.isField_iff_isField hRrK_inj).mpr (Field.toIsField K), algRrK,
    htower, Algebra.IsIntegral.finite⟩

end

@[expose] public section

open Polynomial

universe u v

end

@[expose] public section

open scoped TensorProduct

open Cardinal

universe u v w t

/-- A transcendental element of a field extension gives a family of linearly independent
elements indexed by the base field. -/
lemma Transcendental.cardinal_lift_le_rank {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] {x : L} (hx : Transcendental K x) :
    lift.{v} #K ≤ lift.{u} (Module.rank K L) :=
  hx.linearIndependent_sub_inv.cardinal_lift_le_rank

/-- A field `L` over `K` whose `K`-rank is strictly smaller than `#K` is algebraic
over `K`. -/
lemma Algebra.IsAlgebraic.of_rank_lt_card {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] (h : lift.{u} (Module.rank K L) < lift.{v} #K) :
    Algebra.IsAlgebraic K L := by
  by_contra hna
  obtain ⟨x, hx⟩ :=
    Algebra.transcendental_def.mp (Algebra.transcendental_iff_not_isAlgebraic.mpr hna)
  exact (Transcendental.cardinal_lift_le_rank hx).not_gt h

/-- The rank of a quotient algebra does not exceed the rank of the algebra. -/
theorem Ideal.rank_quotient_le (K : Type u) {A : Type v} [Field K] [CommRing A] [Algebra K A]
    (I : Ideal A) : Module.rank K (A ⧸ I) ≤ Module.rank K A :=
  LinearMap.rank_le_of_surjective (Ideal.Quotient.mkₐ K I).toLinearMap
    (by rw [AlgHom.coe_toLinearMap]; exact Ideal.Quotient.mkₐ_surjective K I)

/-- The base change `K ⊗[k] S` has `K`-rank at most `#S`. -/
theorem rank_baseChange_le_lift_cardinalMk (k : Type*) [CommSemiring k] {S : Type v}
    {K : Type w} [AddCommMonoid S] [Module k S] [Field K] [Algebra k K] :
    Module.rank K (K ⊗[k] S) ≤ Cardinal.lift.{w} (Cardinal.mk S) := by
  have hspan : Submodule.span K (Set.range ⇑(TensorProduct.mk k K S 1)) = ⊤ := by
    rw [← LinearMap.coe_range, ← Submodule.map_top, ← Submodule.baseChange_eq_span,
      Submodule.baseChange_top]
  calc Module.rank K (K ⊗[k] S) = Module.rank K (⊤ : Submodule K (K ⊗[k] S)) :=
        (rank_top K _).symm
    _ = Module.rank K (Submodule.span K (Set.range ⇑(TensorProduct.mk k K S 1))) := by
        rw [hspan]
    _ ≤ Cardinal.mk (Set.range ⇑(TensorProduct.mk k K S 1)) := rank_span_le _
    _ ≤ Cardinal.lift.{w} (Cardinal.mk S) := by
        have h := Cardinal.mk_range_le_lift (f := ⇑(TensorProduct.mk k K S 1))
        rwa [Cardinal.lift_id'.{v, w}, Cardinal.lift_umax.{v, w}] at h

/-- The base change `K ⊗[k] S` has rank smaller than `#K` when `#S < #K`. -/
theorem lift_rank_baseChange_lt (k : Type t) [CommSemiring k] {S : Type v} {K : Type w}
    [CommRing S] [Algebra k S] [Field K] [Algebra k K]
    (hcard : lift.{w} #S < lift.{v} #K) :
    lift.{w} (Module.rank K (K ⊗[k] S)) < lift.{max v w} #K := by
  calc lift.{w} (Module.rank K (K ⊗[k] S)) ≤ lift.{w} (lift.{w} #S) :=
        lift_le.mpr (rank_baseChange_le_lift_cardinalMk k)
    _ = lift.{max v w} (lift.{w} #S) := by simp
    _ < lift.{max v w} (lift.{v} #K) := lift_lt.mpr hcard
    _ = lift.{max v w} #K := by rw [lift_lift]

/-- A domain that is algebraic over a field `K` contained in it is itself a field. -/
lemma Algebra.IsAlgebraic.isField {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] (halg : Algebra.IsAlgebraic K A) : IsField A := by
  have : Algebra.IsIntegral K A := Algebra.isAlgebraic_iff_isIntegral.mp halg
  exact (Algebra.IsIntegral.isField_iff_isField (algebraMap K A).injective).mp (Field.toIsField K)

section RankLoc
variable {K : Type u} {A : Type v} [Field K] [CommRing A] [Algebra K A] (f : A)

/-- The family `n ↦ 1/fⁿ` in `Localization.Away f`. -/
noncomputable def Localization.Away.invPow : ℕ → Localization.Away f :=
  fun n => IsLocalization.mk' (Localization.Away f) 1
    ⟨f ^ n, pow_mem (Submonoid.mem_powers f) n⟩

/-- The family `Localization.Away.invPow f` spans `Localization.Away f` over `A`: every element of
`A[1/f]` is an `A`-linear combination of the powers `1/fⁿ`. -/
theorem Localization.Away.linearCombination_invPow_surjective :
    Function.Surjective (Finsupp.linearCombination A (Localization.Away.invPow f)) := by
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, eq_top_iff]
  rintro x -
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers f) x
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.property
  have hs : IsLocalization.mk' (Localization.Away f) a s =
      a • Localization.Away.invPow f n := by
    rw [Localization.Away.invPow, IsLocalization.smul_mk', mul_one]
    congr 1
    exact Subtype.ext hn.symm
  rw [hs]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_of_mem (Set.mem_range_self n))

/-- The `K`-rank of the localization `A[1/f]` is at most `ℵ₀ * Module.rank K A`. -/
theorem rank_localizationAway_le :
    Module.rank K (Localization.Away f) ≤ Cardinal.aleph0 * Module.rank K A := by
  refine (LinearMap.rank_le_of_surjective
    ((Finsupp.linearCombination A (Localization.Away.invPow f)).restrictScalars K)
    (Localization.Away.linearCombination_invPow_surjective f)).trans_eq ?_
  rw [rank_finsupp]
  simp
end RankLoc

/-- If `ℵ₀ * Module.rank K A < #K` for a `K`-algebra domain `A`, then every nonzero `f : A`
lies outside some maximal ideal. -/
lemma exists_isMaximal_notMem_of_aleph0_mul_rank_lt {K : Type u} {A : Type v} [Field K]
    [CommRing A] [IsDomain A] [Algebra K A]
    (h : lift.{u} (ℵ₀ * Module.rank K A) < lift.{v} #K)
    {f : A} (hf : f ≠ 0) : ∃ M : Ideal A, M.IsMaximal ∧ f ∉ M := by
  have : Nontrivial (Localization.Away f) :=
    OreLocalization.nontrivial_iff.mpr fun ⟨n, hn⟩ ↦ pow_ne_zero n hf hn
  obtain ⟨n, hn⟩ := Ideal.exists_maximal (Localization.Away f)
  let := Ideal.Quotient.field n
  have hrank : lift.{u} (Module.rank K (Localization.Away f ⧸ n)) < lift.{v} #K :=
    (lift_le.mpr ((n.rank_quotient_le K).trans (rank_localizationAway_le f))).trans_lt h
  let φ : A →ₐ[K] Localization.Away f := IsScalarTower.toAlgHom K A _
  refine ⟨_, Ideal.Quotient.maximal_of_isField _ (Algebra.IsAlgebraic.isField
    ((Algebra.IsAlgebraic.of_rank_lt_card hrank).of_injective (Ideal.quotientMapₐ n φ le_rfl)
      (Ideal.quotientMap_injective' (H := le_rfl) le_rfl))), fun hmem ↦ ?_⟩
  exact hn.ne_top (Ideal.eq_top_of_isUnit_mem n hmem (IsLocalization.Away.algebraMap_isUnit f))

/-- **Cardinality Nullstellensatz.** A `K`-algebra domain `A` whose `K`-rank is
strictly smaller than `#K` has trivial Jacobson radical: the intersection of all
its maximal ideals is `0`. -/
lemma Ideal.jacobson_bot_eq_bot_of_rank_lt_card {K : Type u} {A : Type v} [Field K]
    [CommRing A] [IsDomain A] [Algebra K A]
    (hrank : lift.{u} (Module.rank K A) < lift.{v} #K) :
    (⊥ : Ideal A).jacobson = ⊥ := by
  suffices h : ∀ x : A, x ≠ 0 → ∃ M : Ideal A, M.IsMaximal ∧ x ∉ M by
    rw [Ideal.jacobson, eq_bot_iff]
    intro x hx
    simp only [Ideal.mem_bot]
    by_contra hne
    obtain ⟨M, hM, hxM⟩ := h x hne
    exact hxM (Ideal.mem_sInf.mp hx ⟨bot_le, hM⟩)
  rcases lt_or_ge (Module.rank K A) Cardinal.aleph0 with hfin | hinf
  · have : Module.Finite K A := Module.rank_lt_aleph0_iff.mp hfin
    let := (IsField.of_isDomain_of_finite K A).toField
    exact fun x hx ↦ ⟨⊥, Ideal.bot_isMaximal, by simpa using hx⟩
  · exact fun _ ↦ exists_isMaximal_notMem_of_aleph0_mul_rank_lt
      (by rwa [Cardinal.aleph0_mul_eq hinf])

/-- A `K`-algebra of rank smaller than `#K` is a Jacobson ring. -/
theorem isJacobsonRing_of_rank_lt_card {K : Type u} {A : Type v} [Field K] [CommRing A]
    [Algebra K A] (h : lift.{u} (Module.rank K A) < lift.{v} #K) : IsJacobsonRing A := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P hP ↦ ?_
  rw [Ideal.jacobson_eq_iff_jacobson_quotient_eq_bot]
  exact Ideal.jacobson_bot_eq_bot_of_rank_lt_card
    ((lift_le.mpr (P.rank_quotient_le K)).trans_lt h)

/-- The residue field at a maximal ideal of a `K`-algebra of rank smaller than `#K` is
algebraic over `K`. -/
theorem Algebra.isAlgebraic_quotient_of_rank_lt_card {K : Type u} {A : Type v} [Field K]
    [CommRing A] [Algebra K A] (h : lift.{u} (Module.rank K A) < lift.{v} #K)
    (m : Ideal A) [m.IsMaximal] : Algebra.IsAlgebraic K (A ⧸ m) :=
  let := Ideal.Quotient.field m
  Algebra.IsAlgebraic.of_rank_lt_card ((lift_le.mpr (m.rank_quotient_le K)).trans_lt h)

/-- Every residue field of `K ⊗[k] S` is algebraic over `K` when `#S < #K`. -/
@[stacks 046V "(1)"]
theorem Algebra.isAlgebraic_tensorProduct_quotient_of_card_lt (k : Type t) [CommSemiring k]
    (S : Type v) [CommRing S] [Algebra k S] (K : Type w) [Field K] [Algebra k K]
    (hcard : lift.{w} #S < lift.{v} #K) (m : Ideal (K ⊗[k] S)) [m.IsMaximal] :
    Algebra.IsAlgebraic K ((K ⊗[k] S) ⧸ m) :=
  Algebra.isAlgebraic_quotient_of_rank_lt_card (lift_rank_baseChange_lt k hcard) m

/-- The base change `K ⊗[k] S` is Jacobson when `#S < #K`. -/
@[stacks 046V "(2)"]
theorem isJacobsonRing_tensorProduct_of_card_lt (k : Type t) [CommSemiring k]
    (S : Type v) [CommRing S] [Algebra k S] (K : Type w) [Field K] [Algebra k K]
    (hcard : lift.{w} #S < lift.{v} #K) : IsJacobsonRing (K ⊗[k] S) :=
  isJacobsonRing_of_rank_lt_card (lift_rank_baseChange_lt k hcard)

end

@[expose] public section

open Cardinal

universe u v w

end
