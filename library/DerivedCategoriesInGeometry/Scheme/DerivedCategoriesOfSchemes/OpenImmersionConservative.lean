/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/OpenImmersionConservative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictCounit

/-!
# `Rj_*` detects zero objects for an open immersion

Let `j : X ⟶ Y` be an open immersion of schemes. If `K` is an object of `D(𝒪_X)` with `Rj_*K = 0`
then `K = 0`, with no hypothesis on the cohomology sheaves of `K` and at an arbitrary model of the
two derived categories. The counit of the adjunction `j^* ⊣ Rj_*` of
`Scheme/DualityForSchemes/OpenImmersion/DerivedRestrictAdjunction.lean` is invertible, so
`K ≅ j^*(Rj_*K)`, and an additive functor carries a zero object to a zero object.

`Scheme/DerivedCategoriesOfSchemes/GeneratorClauses.lean` deduces that derived pullback along an
open immersion preserves generators ([Stacks, Tag 0BQT]).

## Main results

* `DCAG.Duality.DerivedPushforward.isZero_of_isZero_derivedPushforward_of_isOpenImmersion`: an
  object with zero derived direct image along an open immersion is zero.

## References

* [Stacks Project, Tag 0BQT](https://stacks.math.columbia.edu/tag/0BQT)
* [Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe w u

namespace DCAG.Duality.DerivedPushforward

/-- **Condition (1) of [Stacks, Tag 0BQT] for an open immersion.** Let `j : X ⟶ Y` be an open
immersion of schemes and let `K` be an object of `D(𝒪_X)`. If `Rj_*K` is a zero object then so is
`K`.

Restriction along an open immersion is left adjoint to direct image and the counit of the derived
adjunction `j^* ⊣ Rj_*` is invertible
(`DCAG.Duality.OpenImmersion.isIso_derivedRestrictPushforwardAdjunction_counit_app`), so `K` is
isomorphic to `j^*(Rj_*K)`; `j^*` is additive, so it carries the zero object `Rj_*K` to a zero
object. No quasi-coherence of the cohomology sheaves of `K` is needed. -/
theorem isZero_of_isZero_derivedPushforward_of_isOpenImmersion {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    (K : DerivedCategory X.Modules)
    (h : IsZero ((DCAG.Duality.derivedPushforward j).obj K)) : IsZero K :=
  (Functor.map_isZero (DCAG.Duality.OpenImmersion.derivedRestrict j) h).of_iso
    (asIso
      ((DCAG.Duality.OpenImmersion.derivedRestrictPushforwardAdjunction j).counit.app K)).symm

end DCAG.Duality.DerivedPushforward

end
