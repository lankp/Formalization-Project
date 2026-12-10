/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.Defs
import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The numbered results of [LP26] proved in the second tier

Each numbered result of [LP26] whose tagged declaration needs the modules of `FourierMukaiSpaces`
(AxiomMath's algebraic spaces and Stacks Project), stated against the vocabulary of
`FourierMukai/WeakApproximability/Defs.lean` and proved by `sorry`: the challenge of Lake's
comparator `comparator/Spaces/LP26.json`, whose solution is
`FourierMukaiTest/Comparator/Spaces/LP26.lean`.  The results whose proofs need Mathlib alone are
stated in `Preprints/LP26.lean`; a result is stated in one of the two.  A theorem is named as
there.  The results not stated are listed, with the reason, in `Preprints/LP26.todo`.

## Implementation notes

`Mathlib.Combinatorics.Quiver.ReflQuiver` is imported for its instance `catToReflQuiver`, which
the solution's imports contain: with it, a morphism type `X ⟶ Y` elaborates to the same term in
the challenge and in the solution, as the comparator requires.

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
-/

namespace LP26

section

open RelativeWeakApprox RelativeWeakApprox.PaperM2
open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{v} C]

/-- **Remark 5.1** (unlabelled), the "only if" direction of Theorem 1.1
(`thm:glueing_weak_approx`), [Burke/Neeman/Pauwels:2023, Remark 3].  If a triangulated category
`C` with small coproducts is weakly approximable, every compact object `G'` of `C`, in particular
every compact generator, satisfies `Hom(G', G'[n]) = 0` for all `n ≫ 0`.

Source statement: The `only if' direction is \cite[Remark 3]{Burke/Neeman/Pauwels:2023}.  The
direction, in the proof of \Cref{thm:glueing_weak_approx}: First, let $\mathcal{D}$ be weakly
approximable. [...] Hence, for all $n\geq A^\prime$, $\operatorname{Hom}(G^\prime,G^\prime[n])=0$.
This argument applies to every compact generator of $\mathcal{D}$. -/
theorem remark_5_1_only_if (h : SatisfiesPaperWA C) {G' : C} (hG'c : IsCompactAb G') :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0 := by
  sorry

end

end LP26
