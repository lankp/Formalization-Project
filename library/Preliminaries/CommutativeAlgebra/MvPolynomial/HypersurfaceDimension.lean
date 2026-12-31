/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MvPolynomial/HypersurfaceDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.MvPolynomial.RegularRing

/-!
# The dimension of a hypersurface in affine space

Let `k[ι]` be a polynomial ring in finitely many variables over a field.

## Main results

* `DCAG.MvPolynomial.height_eq_natCard_of_isMaximal`: every maximal ideal has height `#ι`.
* `DCAG.MvPolynomial.ringKrullDim_quotient_span_singleton_add_one`: `dim k[ι]/(f) + 1 = #ι` for
  every `f` that is neither zero nor a unit.

## References

* [Stacks Project, Tag 00OQ](https://stacks.math.columbia.edu/tag/00OQ)
* [Stacks Project, Tag 00KW](https://stacks.math.columbia.edu/tag/00KW)
-/

@[expose] public noncomputable section

open scoped nonZeroDivisors

universe u v

namespace DCAG.MvPolynomial

variable (k : Type u) [Field k] (ι : Type v) [Finite ι]

/-- The Krull dimension of a polynomial ring over a field in finitely many variables is the number
of variables. See also [EGA, IV 5.5.4]. -/
theorem ringKrullDim_mvPolynomial :
    ringKrullDim (MvPolynomial ι k) = (Nat.card ι : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp [ENat.card_eq_coe_natCard]

/-- This is the third conjunct of Tag 00OQ, which gives the Krull dimension of the localization at
an arbitrary maximal ideal, read as a height. -/
theorem height_eq_natCard_of_isMaximal (𝔪 : Ideal (MvPolynomial ι k)) [𝔪.IsMaximal] :
    𝔪.height = (Nat.card ι : ℕ∞) := by
  obtain ⟨-, -, hloc⟩ :=
    MvPolynomial.isRegularRing_and_iSup_projectiveDimension_eq
      k ι
  obtain ⟨-, hdim⟩ := hloc 𝔪 (Localization.AtPrime 𝔪)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔪 (Localization.AtPrime 𝔪)] at hdim
  exact_mod_cast hdim

/-- Cancellation of `+ 1` against a positive natural number in `WithBot ℕ∞`, which is where
Krull dimensions live. -/
private theorem eq_natCast_of_add_one_eq {d : WithBot ℕ∞} {n : ℕ}
    (h : d + 1 = ((n + 1 : ℕ) : WithBot ℕ∞)) : d = (n : WithBot ℕ∞) := by
  have hbot : d ≠ ⊥ := by
    rintro rfl
    rw [WithBot.bot_add, eq_comm] at h
    simp at h
  lift d to ℕ∞ using hbot with e
  have he : e + 1 = ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast h
  have hetop : e ≠ ⊤ := by
    rintro rfl
    rw [top_add, eq_comm] at he
    simp at he
  lift e to ℕ using hetop with m
  have hm : m + 1 = n + 1 := by exact_mod_cast he
  simp_all

/-- In particular the quotient need not be a domain, nor reduced: `k[x, y]/(xy)` and `k[x, y]/(x²)`
are both one-dimensional. -/
theorem ringKrullDim_quotient_span_singleton_add_one (f : MvPolynomial ι k) (hf0 : f ≠ 0)
    (hfu : ¬ IsUnit f) :
    ringKrullDim (MvPolynomial ι k ⧸ Ideal.span {f}) + 1 = (Nat.card ι : WithBot ℕ∞) := by
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal (Ideal.span {f})
    (fun h ↦ hfu (Ideal.span_singleton_eq_top.mp h))
  have := h𝔪
  rw [← ringKrullDim_mvPolynomial k ι]
  refine Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hf0) (p := 𝔪) ?_ (hle (Ideal.mem_span_singleton_self f))
  rw [height_eq_natCard_of_isMaximal k ι 𝔪, ringKrullDim_mvPolynomial k ι]
  norm_cast

/-- A hypersurface in affine `(n+1)`-space over a field has dimension `n`, whatever its
singularities and whether or not it is reduced or irreducible. -/
theorem ringKrullDim_quotient_span_singleton {n : ℕ} (hn : Nat.card ι = n + 1)
    (f : MvPolynomial ι k) (hf0 : f ≠ 0) (hfu : ¬ IsUnit f) :
    ringKrullDim (MvPolynomial ι k ⧸ Ideal.span {f}) = (n : WithBot ℕ∞) :=
  eq_natCast_of_add_one_eq
    (hn ▸ ringKrullDim_quotient_span_singleton_add_one k ι f hf0 hfu)

end DCAG.MvPolynomial
