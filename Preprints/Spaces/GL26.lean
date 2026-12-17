/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Defs
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms
import StacksFrontier.AlgebraicGeometry.Spaces.Separated

/-!
# The numbered results of [GL26] proved in the second tier

Each numbered result of [GL26] whose tagged declaration needs the modules of `FourierMukaiSpaces`
(AxiomMath's algebraic spaces) and whose statement does not involve the derived category, stated
against the vocabulary of `FourierMukai/AlgebraicSpace/Defs.lean` and proved by `sorry`: the
challenge of Lake's comparator `comparator/Spaces/GL26.json`, whose solution is
`FourierMukaiTest/Comparator/Spaces/GL26.lean`.  The results whose proofs need Mathlib alone are
stated in `Preprints/GL26.lean`; a result is stated in one tier.  A theorem is named after the
label of its result.  The results not stated are listed, with the reason, in
`Preprints/GL26.todo`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open RelativeFM.Spaces.Statements RelativeFM.Spaces.Points

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 2.8** (`lem:factor_residual_gerbes`): let `X` be an algebraic space.  A morphism
`t : Spec k ⟶ X` from the spectrum of a field (with `Spec k` in the site and structure morphism
`σ`) whose image contains `p ∈ |X|` represents `p`.  Since `|Spec k|` is a point, "contains `p`"
is "`t(Spec k) = p`".

Source statement: Let $X$ be an algebraic space.  If $t\colon \operatorname{Spec}(k)\to X$ is a
morphism from a field such that $t(\operatorname{Spec}(k))=p$, then $t$ represents $p$ (see
[Stacks, Tag 03BT]). -/
theorem lem_factor_residual_gerbes {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} {X : AlgebraicSpaces B S hS} (t : fieldSpace hS hk σ ⟶ X)
    {p : Pts X} (hp : p ∈ Set.range (ptsMap t)) : (ofHom t).Represents p := by
  sorry

/-- **Remark 3.11** (`rmk:topological_fact_for_stacks`): on a quasi-compact quasi-separated
algebraic space `X`, every point is a generalization of a closed point.  Quasi-separated is
absolute quasi-separatedness (Stacks 03BS (3)), which needs the terminal scheme in the site.

Source statement: By [Stacks, Tag 03I7], a quasi-separated algebraic space is decent.
Moreover, [Stacks, Tag 03K3] shows that a decent algebraic space has a Kolmogorov underlying
topological space.  Also, from [Stacks, Tag 005E], any nonempty quasi-compact Kolmogorov
topological space contains a closed point.  Hence, any $p\in |X|$ is the generalization of a
closed point $p^\prime \in |X|$. -/
theorem rmk_topological_fact_for_stacks (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (q : Pts X) :
    ∃ p : Pts X, IsClosedPt p ∧ p ∈ closure ({q} : Set (Pts X)) := by
  sorry

end

end GL26
