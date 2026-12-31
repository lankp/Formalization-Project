/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Thickenings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.Tags.StacksAttribute

/-!
# Thickenings of schemes

## Main definitions

* `DCAG.Thickenings.IsThickening`: a surjective closed immersion.
* `DCAG.Thickenings.IsFirstOrderThickening`: a closed immersion with ideal sheaf of square zero.
* `DCAG.Thickenings.IsFiniteOrderThickening`: a closed immersion with nilpotent ideal sheaf.

## Main results

* `DCAG.Thickenings.isThickening_of_ker_pow_eq_bot`: a closed immersion with nilpotent ideal sheaf
  is a thickening.

## References

* [Stacks Project, Tag 04EX](https://stacks.math.columbia.edu/tag/04EX)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Thickenings

/-- A thickening is a surjective closed immersion. -/
@[stacks 04EX "part (1): thickening"]
abbrev IsThickening {X X' : Scheme.{u}} (i : X ⟶ X') : Prop :=
  IsClosedImmersion i ∧ Function.Surjective i

/-- A thickening of first order is a closed immersion with ideal sheaf of square zero. -/
@[stacks 04EX "part (2): first-order thickening"]
abbrev IsFirstOrderThickening {X X' : Scheme.{u}} (i : X ⟶ X') : Prop :=
  IsClosedImmersion i ∧ i.ker ^ 2 = ⊥

/-- A thickening of finite order is a closed immersion with nilpotent ideal sheaf. -/
@[stacks 04EX "part (3): finite-order thickening"]
abbrev IsFiniteOrderThickening {X X' : Scheme.{u}} (i : X ⟶ X') : Prop :=
  IsClosedImmersion i ∧ ∃ n : ℕ, i.ker ^ (n + 1) = ⊥

/-- A closed immersion with nilpotent ideal sheaf is a thickening. -/
theorem isThickening_of_ker_pow_eq_bot {X X' : Scheme.{u}} (i : X ⟶ X')
    (hi : IsClosedImmersion i) {n : ℕ} (hn : i.ker ^ (n + 1) = ⊥) :
    IsThickening i := by
  refine ⟨hi, ?_⟩
  rw [← Set.range_eq_univ, ← i.isClosedEmbedding.isClosed_range.closure_eq,
    ← Scheme.Hom.support_ker]
  simpa only [Scheme.IdealSheafData.support_pow_succ,
    Scheme.IdealSheafData.support_bot, TopologicalSpace.Closeds.coe_top] using
    congrArg (fun J : X'.IdealSheafData ↦ (J.support : Set X')) hn

/-- A thickening of first order is a thickening. -/
theorem IsFirstOrderThickening.isThickening {X X' : Scheme.{u}} {i : X ⟶ X'}
    (hi : IsFirstOrderThickening i) : IsThickening i :=
  isThickening_of_ker_pow_eq_bot i hi.1 (by simpa using hi.2)

add_to_stacks 04EX "parts (5) and (6): morphisms of thickenings, also over a base"
  CategoryTheory.Arrow.Hom

end DCAG.Thickenings
