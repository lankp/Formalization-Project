/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HighTwistDevissage/Descending.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Basic

/-!
# Vanishing of a cohomological `δ`-functor on large twists

Let `D` be a cohomological `δ`-functor from an abelian category `A` to a preadditive category, `P` a
property of objects of `A` and `T d : A ⥤ A`, `d : ℤ`, a family of functors.  Suppose that `Dᵖ(T d
X) = 0` for `X` in `P` and `p > e`, and that every `X` in `P` is the quotient in a short exact
sequence whose twists are exact, whose subobject is in `P` and whose middle term has twists without
cohomology in positive degrees for large `d`.  Then `Dᵖ(T d X) = 0` for `X` in `P`, `p > 0` and
large `d`.

## Main results

* `DCAG.HighTwistDevissage.exists_isZero_obj_twist_of_descending_devissage`: this statement.
* `DCAG.HighTwistDevissage.isZero_obj_X₃`, `DCAG.HighTwistDevissage.isZero_obj_X₁_succ`,
  `DCAG.HighTwistDevissage.isZero_obj_X₂`: a term of the long exact sequence vanishes if its two
  neighbours do.

## References

* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
-/

@[expose] public section

universe v v' u u'

namespace DCAG.HighTwistDevissage

open CategoryTheory CategoryTheory.Limits

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B]
  [Preadditive B]

section

variable (D : DeltaFunctor A B) {S : ShortComplex A}

/-- Let `0 → X₁ → X₂ → X₃ → 0` be a short exact sequence.  If `Dⁿ(X₂) = 0` and `Dⁿ⁺¹(X₁) = 0`, then
`Dⁿ(X₃) = 0`. -/
theorem isZero_obj_X₃ (hS : S.ShortExact) (n : ℕ) (h₂ : IsZero ((D.functor n).obj S.X₂))
    (h₁ : IsZero ((D.functor (n + 1)).obj S.X₁)) : IsZero ((D.functor n).obj S.X₃) :=
  have : Mono (D.δ hS n) :=
    D.mono_δ_of_map_g_eq_zero hS n (h₂.eq_zero_of_src ((D.functor n).map S.g))
  IsZero.of_mono_eq_zero (D.δ hS n) (h₁.eq_zero_of_tgt (D.δ hS n))

/-- Let `0 → X₁ → X₂ → X₃ → 0` be a short exact sequence.  If `Dⁿ⁺¹(X₂) = 0` and `Dⁿ(X₃) = 0`, then
`Dⁿ⁺¹(X₁) = 0`. -/
theorem isZero_obj_X₁_succ (hS : S.ShortExact) (n : ℕ)
    (h₂ : IsZero ((D.functor (n + 1)).obj S.X₂)) (h₃ : IsZero ((D.functor n).obj S.X₃)) :
    IsZero ((D.functor (n + 1)).obj S.X₁) :=
  have : Epi (D.δ hS n) :=
    D.epi_δ_of_map_f_eq_zero hS n (h₂.eq_zero_of_tgt ((D.functor (n + 1)).map S.f))
  IsZero.of_epi_eq_zero (D.δ hS n) (h₃.eq_zero_of_src (D.δ hS n))

variable [HasZeroObject B]

/-- Let `0 → X₁ → X₂ → X₃ → 0` be a short exact sequence.  If `Dⁿ(X₁) = 0` and `Dⁿ(X₃) = 0`, then
`Dⁿ(X₂) = 0`. -/
theorem isZero_obj_X₂ (hS : S.ShortExact) (n : ℕ) (h₁ : IsZero ((D.functor n).obj S.X₁))
    (h₃ : IsZero ((D.functor n).obj S.X₃)) : IsZero ((D.functor n).obj S.X₂) :=
  have : Mono ((D.functor n).map S.g) :=
    (ShortComplex.exact_iff_mono _ (h₁.eq_zero_of_src ((D.functor n).map S.f))).1
      (D.exact_map hS n)
  IsZero.of_mono_eq_zero ((D.functor n).map S.g) (h₃.eq_zero_of_tgt _)

end

section Twisted

variable (D : DeltaFunctor A B) (T : ℤ → A ⥤ A) [∀ d : ℤ, (T d).PreservesZeroMorphisms]
  (P : A → Prop) (e : ℕ)

/-- Under the hypotheses of `exists_isZero_obj_twist_of_descending_devissage`, `Dᵖ(T d X) = 0` for
`X` in `P`, `p > e - k` positive and large `d`. -/
theorem exists_isZero_obj_twist_of_descending_devissage_of_lt
    (hbound : ∀ p : ℕ, e < p → ∀ X : A, P X → ∀ d : ℤ, IsZero ((D.functor p).obj ((T d).obj X)))
    (step : ∀ X : A, P X → ∃ S : ShortComplex A, S.X₃ = X ∧ P S.X₁ ∧
      (∀ d : ℤ, (S.map (T d)).ShortExact) ∧
      ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d → ∀ m : ℕ, 0 < m →
        IsZero ((D.functor m).obj ((T d).obj S.X₂))) :
    ∀ k p : ℕ, 0 < p → e < p + k → ∀ X : A, P X →
      ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d → IsZero ((D.functor p).obj ((T d).obj X)) := by
  intro k
  induction k with
  | zero =>
    intro p _ hlt X hX
    exact ⟨0, fun d _ => hbound p (by lia) X hX d⟩
  | succ k ih =>
    intro p hp hlt X hX
    by_cases hep : e < p
    · exact ⟨0, fun d _ => hbound p hep X hX d⟩
    · obtain ⟨S, hX₃, hP₁, hSE, d₂, hd₂⟩ := step X hX
      subst hX₃
      obtain ⟨d₁, hd₁⟩ := ih (p + 1) (by lia) (by lia) S.X₁ hP₁
      refine ⟨max d₁ d₂, fun d hd => ?_⟩
      exact isZero_obj_X₃ D (hSE d) p
        (hd₂ d (le_trans (le_max_right d₁ d₂) hd) p hp)
        (hd₁ d (le_trans (le_max_left d₁ d₂) hd))

/-- Suppose that `Dᵖ(T d X) = 0` for `X` in `P`, all `d` and `p > e`, and that every `X` in `P` is
the quotient in a short exact sequence whose twists are exact, whose subobject is in `P` and whose
middle term `X₂` satisfies `Dᵐ(T d X₂) = 0` for `m > 0` and large `d`.  Then `Dᵖ(T d X) = 0` for `X`
in `P`, `p > 0` and large `d`. -/
theorem exists_isZero_obj_twist_of_descending_devissage
    (hbound : ∀ p : ℕ, e < p → ∀ X : A, P X → ∀ d : ℤ, IsZero ((D.functor p).obj ((T d).obj X)))
    (step : ∀ X : A, P X → ∃ S : ShortComplex A, S.X₃ = X ∧ P S.X₁ ∧
      (∀ d : ℤ, (S.map (T d)).ShortExact) ∧
      ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d → ∀ m : ℕ, 0 < m →
        IsZero ((D.functor m).obj ((T d).obj S.X₂)))
    (p : ℕ) (hp : 0 < p) (X : A) (hX : P X) :
    ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d → IsZero ((D.functor p).obj ((T d).obj X)) :=
  exists_isZero_obj_twist_of_descending_devissage_of_lt D T P e hbound step (e + 1) p hp
    (by lia) X hX

end Twisted

end DCAG.HighTwistDevissage

end
