/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AffineBlowup/ChartEquiv.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.AffineBlowup.Valuation
public import Preliminaries.CommutativeAlgebra.Blowup.Basic

/-!
# Two constructions of the affine blowup algebra

Let `a ∈ I ⊆ R`. The affine blowup algebra is constructed as the quotient `Blowup I a` of the formal
fractions `x / aⁿ`, and as a subalgebra of `Localization.Away a`.  This file identifies the two.

## Main definitions

* `DCAG.AffineBlowup.awayDiv a n x`: the element `x / aⁿ` of `Localization.Away a`.
* `DCAG.AffineBlowup.blowupToAway`: the map `Blowup I a → Localization.Away a`.
* `DCAG.AffineBlowup.blowupEquivAffineBlowupAlgebra`: the isomorphism of `Blowup I a` with the
  subalgebra.

## Main results

* `DCAG.AffineBlowup.awayDiv_eq_awayDiv_iff`: equality of fractions.
* `DCAG.AffineBlowup.blowupToAway_injective`, `DCAG.AffineBlowup.range_blowupToAway`: the map is
  injective, and its image is the subalgebra.

## References

* [Stacks, Tag 052Q](https://stacks.math.columbia.edu/tag/052Q) (the affine blowup algebra)
* [Stacks, Tag 053I](https://stacks.math.columbia.edu/tag/053I) (blowing up and flatness)
-/

@[expose] public section

namespace DCAG.AffineBlowup

variable {R : Type*} [CommRing R]

/-!
### Fractions with a power of `a` as denominator
-/

section AwayDiv

variable (a : R)

/-- The power `aⁿ` belongs to the submonoid `Submonoid.powers a` at which `Localization.Away a` is
the localization. -/
theorem pow_mem_powers (n : ℕ) : a ^ n ∈ Submonoid.powers a :=
  (Submonoid.mem_powers_iff _ _).mpr ⟨n, rfl⟩

/-- The element `x / aⁿ` of the localization `R_a = Localization.Away a`, for `x : R` and
`n : ℕ`. This is the value taken by the comparison map `blowupToAway` on the class of the
representative `⟨n, x, _⟩`. -/
noncomputable def awayDiv (n : ℕ) (x : R) : Localization.Away a :=
  IsLocalization.mk' (Localization.Away a) x ⟨a ^ n, pow_mem_powers a n⟩

/-- Clearing the denominator: `(x / aⁿ) · aⁿ = x` in `Localization.Away a`. -/
theorem awayDiv_mul_pow (n : ℕ) (x : R) :
    awayDiv a n x * algebraMap R (Localization.Away a) a ^ n
      = algebraMap R (Localization.Away a) x := by
  simpa [awayDiv, map_pow] using
    IsLocalization.mk'_spec (Localization.Away a) x ⟨a ^ n, pow_mem_powers a n⟩

/-- An element of `Localization.Away a` equals `x / aⁿ` exactly when multiplying it by `aⁿ`
gives `x`. -/
theorem eq_awayDiv_iff {n : ℕ} {x : R} {z : Localization.Away a} :
    z = awayDiv a n x ↔
      z * algebraMap R (Localization.Away a) a ^ n = algebraMap R (Localization.Away a) x := by
  rw [awayDiv, IsLocalization.eq_mk'_iff_mul_eq]
  simp [map_pow]

/-- A fraction with denominator `a⁰ = 1` is the image of its numerator. -/
@[simp] theorem awayDiv_zero (x : R) :
    awayDiv a 0 x = algebraMap R (Localization.Away a) x :=
  ((eq_awayDiv_iff a).mpr (by simp)).symm

/-- The fractions `x / aⁿ` and `y / aᵐ` are equal in `Localization.Away a` if and only if
`aᵏ (aᵐ x - aⁿ y) = 0` for some `k`. -/
theorem awayDiv_eq_awayDiv_iff (n m : ℕ) (x y : R) :
    awayDiv a n x = awayDiv a m y ↔ ∃ k : ℕ, a ^ k * (a ^ m * x - a ^ n * y) = 0 := by
  have hmk : awayDiv a n x = awayDiv a m y ↔
      algebraMap R (Localization.Away a) (a ^ m * x)
        = algebraMap R (Localization.Away a) (a ^ n * y) :=
    IsLocalization.mk'_eq_iff_eq (M := Submonoid.powers a) (S := Localization.Away a)
      (x₁ := x) (x₂ := y) (y₁ := ⟨a ^ n, pow_mem_powers a n⟩) (y₂ := ⟨a ^ m, pow_mem_powers a m⟩)
  rw [hmk, IsLocalization.eq_iff_exists (M := Submonoid.powers a) (S := Localization.Away a)]
  simp only [mul_sub, sub_eq_zero, Subtype.exists, Submonoid.mem_powers_iff, exists_prop,
    exists_exists_eq_and]

end AwayDiv

/-!
### The comparison map into the localization
-/

section Comparison

variable {I : Ideal R} {a : R}

/-- Membership in the subalgebra model `affineBlowupAlgebra I a ha`, unfolded. -/
theorem mem_affineBlowupAlgebra (ha : a ∈ I) {y : Localization.Away a} :
    y ∈ affineBlowupAlgebra I a ha ↔ ∃ (n : ℕ) (x : R), x ∈ I ^ n ∧
      y * algebraMap R (Localization.Away a) a ^ n = algebraMap R (Localization.Away a) x :=
  Iff.rfl

/-- The underlying function of the comparison map, sending the class of the representative
`⟨n, x, _⟩` of `Blowup I a` to the fraction `x / aⁿ` of `Localization.Away a`. It is
well defined by `awayDiv_eq_awayDiv_iff`. -/
noncomputable def blowupToAwayFun : Blowup I a → Localization.Away a :=
  Quotient.lift (fun p : BlowupRepr I ↦ awayDiv a p.deg p.num)
    fun p q h ↦ (awayDiv_eq_awayDiv_iff a p.deg q.deg p.num q.num).mpr h

variable [ha : Fact (a ∈ I)]

/-- The `R`-algebra map from the quotient model `Blowup I a` to the localization
`R_a = Localization.Away a` sending the class of `⟨n, x, _⟩` to `x / aⁿ`. -/
noncomputable def blowupToAway : Blowup I a →ₐ[R] Localization.Away a where
  toFun := blowupToAwayFun
  map_one' := (awayDiv_zero a (1 : R)).trans (map_one _)
  map_mul' := by
    intro u v
    induction u using Quotient.inductionOn with | _ p =>
    induction v using Quotient.inductionOn with | _ q =>
    change awayDiv a (p.deg + q.deg) (p.num * q.num)
      = awayDiv a p.deg p.num * awayDiv a q.deg q.num
    refine ((eq_awayDiv_iff a).mpr ?_).symm
    rw [pow_add, map_mul, ← awayDiv_mul_pow a p.deg p.num, ← awayDiv_mul_pow a q.deg q.num]
    ring
  map_zero' := (awayDiv_zero a (0 : R)).trans (map_zero _)
  map_add' := by
    intro u v
    induction u using Quotient.inductionOn with | _ p =>
    induction v using Quotient.inductionOn with | _ q =>
    change awayDiv a (p.deg + q.deg) (a ^ q.deg * p.num + a ^ p.deg * q.num)
      = awayDiv a p.deg p.num + awayDiv a q.deg q.num
    refine ((eq_awayDiv_iff a).mpr ?_).symm
    rw [pow_add, map_add, map_mul, map_mul, map_pow, map_pow,
      ← awayDiv_mul_pow a p.deg p.num, ← awayDiv_mul_pow a q.deg q.num]
    ring
  commutes' r := awayDiv_zero a r

/-- The comparison map sends the class of `⟨n, x, _⟩` to the fraction `x / aⁿ`. -/
@[simp] theorem blowupToAway_mk (p : BlowupRepr I) :
    blowupToAway (Blowup.mk p : Blowup I a) = awayDiv a p.deg p.num := rfl

/-- The comparison map is injective. -/
theorem blowupToAway_injective :
    Function.Injective (blowupToAway (I := I) (a := a)) := by
  intro u v huv
  induction u using Quotient.inductionOn with | _ p =>
  induction v using Quotient.inductionOn with | _ q =>
  exact Blowup.mk_eq_mk.mpr ((awayDiv_eq_awayDiv_iff a p.deg q.deg p.num q.num).mp huv)

/-- The image of `Blowup I a` in `Localization.Away a` is `affineBlowupAlgebra I a`. -/
theorem range_blowupToAway :
    (blowupToAway (I := I) (a := a)).range = affineBlowupAlgebra I a ha.out := by
  refine le_antisymm ?_ ?_
  · rintro z ⟨u, rfl⟩
    induction u using Quotient.inductionOn with | _ p =>
    exact (mem_affineBlowupAlgebra ha.out).mpr
      ⟨p.deg, p.num, p.num_mem, awayDiv_mul_pow a p.deg p.num⟩
  · intro y hy
    obtain ⟨n, x, hx, hyx⟩ := (mem_affineBlowupAlgebra ha.out).mp hy
    exact ⟨Blowup.mk ⟨n, x, hx⟩, ((eq_awayDiv_iff a).mpr hyx).symm⟩

/-- The quotient model `Blowup I a` is isomorphic, as an `R`-algebra, to the subalgebra model
`affineBlowupAlgebra I a ha`. -/
noncomputable def blowupEquivAffineBlowupAlgebra :
    Blowup I a ≃ₐ[R] affineBlowupAlgebra I a ha.out :=
  (AlgEquiv.ofInjective _ blowupToAway_injective).trans
    (Subalgebra.equivOfEq _ _ range_blowupToAway)

end Comparison

/-!
### Transfer of the nonzero-fibre condition
-/

/-! ### The map into the field of fractions -/

end DCAG.AffineBlowup
