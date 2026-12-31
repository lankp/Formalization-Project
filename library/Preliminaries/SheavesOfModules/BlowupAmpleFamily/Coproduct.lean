/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BlowupAmpleFamily/Coproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The inclusions into a disjoint union of two schemes are closed immersions

## Main definitions

* `DCAG.BlowupAmpleFamily.summand`: the summands of `A ⨿ B`, indexed by `WalkingPair`.
* `DCAG.BlowupAmpleFamily.summandι`: the inclusion of a summand of `A ⨿ B`.

## Main results

* `DCAG.BlowupAmpleFamily.isClosedImmersion_inl`: the first inclusion of a binary coproduct of
  schemes is a closed immersion.
* `DCAG.BlowupAmpleFamily.isClosedImmersion_inr`: the second inclusion of a binary coproduct of
  schemes is a closed immersion.
* `DCAG.BlowupAmpleFamily.isClosedImmersion_summandι`: the inclusion of a summand of `A ⨿ B` is a
  closed immersion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u v w

namespace DCAG.BlowupAmpleFamily

section Coprod

variable (A B : Scheme.{u})

/-- The first inclusion of a binary coproduct of schemes is a closed immersion. -/
theorem isClosedImmersion_inl : IsClosedImmersion (coprod.inl : A ⟶ A ⨿ B) :=
  .of_isPreimmersion _ <| (isCompl_range_inl_inr A B).eq_compl ▸
    (IsOpenImmersion.isOpen_range (coprod.inr : B ⟶ A ⨿ B)).isClosed_compl

/-- The second inclusion of a binary coproduct of schemes is a closed immersion. -/
theorem isClosedImmersion_inr : IsClosedImmersion (coprod.inr : B ⟶ A ⨿ B) :=
  .of_isPreimmersion _ <| (isCompl_range_inl_inr A B).symm.eq_compl ▸
    (IsOpenImmersion.isOpen_range (coprod.inl : A ⟶ A ⨿ B)).isClosed_compl

/-- The summands of `A ⨿ B`, indexed by `WalkingPair`. -/
abbrev summand (j : WalkingPair) : Scheme.{u} := (pair A B).obj ⟨j⟩

/-- The inclusion of a summand of `A ⨿ B`. -/
abbrev summandι (j : WalkingPair) : summand A B j ⟶ A ⨿ B := colimit.ι (pair A B) ⟨j⟩

/-- The inclusion of a summand of `A ⨿ B` is a closed immersion. -/
instance isClosedImmersion_summandι (j : WalkingPair) : IsClosedImmersion (summandι A B j) := by
  cases j
  · exact isClosedImmersion_inl A B
  · exact isClosedImmersion_inr A B

end Coprod

end DCAG.BlowupAmpleFamily

end
