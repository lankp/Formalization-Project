/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/RestrictPullbackCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The composition coherence of `restrictFunctorIsoPullback`

Mathlib's `AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback` identifies the
restriction functor along an open immersion `f : X ⟶ Y` with the pullback functor along `f`.  It
is defined as `CategoryTheory.Adjunction.leftAdjointUniq`, the comparison of two left adjoints of
`AlgebraicGeometry.Scheme.Modules.pushforward f`, and Mathlib proves no coherence for it at all:
nothing relates it to the two composition isomorphisms
`AlgebraicGeometry.Scheme.Modules.restrictFunctorComp` and
`AlgebraicGeometry.Scheme.Modules.pullbackComp`, so an iterated restriction cannot be compared
with an iterated pullback.

This file supplies that coherence.  For open immersions `f : X ⟶ Y` and `g : Y ⟶ Z` the square

```
restrictFunctor (f ≫ g)  ---------------------->  pullback (f ≫ g)
        |                                                 ^
        | restrictFunctorComp f g                         | pullbackComp f g
        v                                                 |
restrictFunctor g ⋙ restrictFunctor f  ------->  pullback g ⋙ pullback f
```

commutes, the horizontal arrows being `restrictFunctorIsoPullback` and its whiskerings.

## Implementation notes

`restrictFunctorIsoPullback` is a `leftAdjointUniq`, so it is pinned down by *uniqueness of the
left-adjoint comparison*: `CategoryTheory.conjugateEquiv` is a bijection between natural
transformations `pullback f ⟶ restrictFunctor f` and natural transformations
`pushforward f ⟶ pushforward f`, and the comparison is the transformation whose conjugate is the
identity (`conjugateEquiv_restrictFunctorIsoPullback_inv`).  Conjugation turns composition into
composition (`CategoryTheory.conjugateEquiv_comp`) and whiskering into whiskering
(`CategoryTheory.conjugateEquiv_whiskerLeft`, `CategoryTheory.conjugateEquiv_whiskerRight`), so
the whole square is proved once its four links are conjugated.  Three of the four conjugates are
already available: two are the identity by the lemma just quoted, and the pullback link is
Mathlib's `AlgebraicGeometry.Scheme.Modules.conjugateEquiv_pullbackComp_inv`.

The one genuinely new input is `conjugateEquiv_restrictFunctorComp_inv`, the conjugate of the
restriction composition isomorphism.  It is tractable because the pushforward side of all of
these adjunctions is the identity on sections — this is Mathlib's
`AlgebraicGeometry.Scheme.Modules.pushforwardComp_hom_app_app` — so the conjugate becomes a
composite of four restriction maps of one presheaf which returns to the open it started from,
and the category of opens is thin (`presheaf_map_comp₄_eq_id`).
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

open Scheme.Modules

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [IsOpenImmersion f] [IsOpenImmersion g]

/-! ### The coherence along an equality of open immersions

When the composite `f ≫ g` is an open immersion `k` presented differently — `X.homOfLE e ≫ W.ι`
presented as `V.ι`, say — the comparison is `restrictFunctorComp` followed by
`AlgebraicGeometry.Scheme.Modules.restrictFunctorCongr`.  The two lemmas below carry that
reindexing across the coherence.
-/

/-- `restrictFunctorCongr` along the trivial equality is the identity. -/
theorem restrictFunctorCongr_rfl (f : X ⟶ Y) [IsOpenImmersion f] :
    (restrictFunctorCongr (rfl : f = f)).hom = 𝟙 _ := by
  refine NatTrans.ext (funext fun M => Scheme.Modules.hom_ext _ _ fun U => ?_)
  simp
  rfl

end DCAG.AlgebraicGeometry.ModuleLimits
