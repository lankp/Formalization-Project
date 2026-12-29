/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionsExact/Discharge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.AffineVanishing.Basic
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic

/-!
# The long exact cohomology sequence over an open, and [Stacks, Tag 01EW] without it

`library/Preliminaries/CohomologyOfSheaves/AffineVanishing/Basic.lean` reduces [Stacks, Tag 01EW] to
four
named statements, the first of which is `DCAG.CohomologyVanishing.IsCohomologyDeltaFunctor`:
a cohomological δ-functor on `Mod(𝒪_X)` whose degree-zero part is `Γ(U, -)` and whose
positive-degree parts are the cohomology functors `Hⁿ(U, -)`. Equivalently, the long exact
cohomology sequence over the open `U`.

This file discharges it. The δ-functor is
`DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (secF R U)`, the `ℕ`-indexed
right derived δ-functor of `Γ(U, -)`, and the resulting capstone
`DCAG.CohomologyVanishing.higherCohomology_isZero_of_cechGaps` carries only the three
*remaining* gaps of the tag — [Stacks, Tag 01EP], the degreewise form of [Stacks, Tag 01EU], and
[Stacks, Tag 01EU] itself.

## Main results

* `DCAG.CohomologyVanishing.isCohomologyDeltaFunctor_rightDerived`: the right derived
  δ-functor of `Γ(U, -)` realizes the cohomology over `U`, i.e. the long exact cohomology
  sequence over `U`.

No tag attribute is attached. Tag 01EW belongs to the cohomology chapters, and three of its four
inputs are still hypotheses here, so a tag would misreport the tag as formalized.

## Implementation notes

**Why both fields are cheap.** `isoZero` is `CategoryTheory.Functor.rightDerivedZeroIsoSelf`,
whose one side condition is left exactness of `Γ(U, -)`; that is
`DCAG.SectionsExact.preservesFiniteLimits_secF`, and it was the last thing missing.

`isoSucc` is `Iso.refl`. This is worth recording rather than rediscovering:
`DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives_functor` holds by `rfl`, so
the degree-`m+1` part of the δ-functor *is* `(secF R U).rightDerived (m + 1)`, which is the
definition of `Hfunctor R U (m + 1)`. The two sides are the same functor, not merely isomorphic
ones, and no transport along the `ℕ`/`ℤ` indexing comparison is needed in positive degrees — the
comparison is already spent inside `rightDerivedDeltaFunctorOfEnoughInjectives`.

**The derived-category hypotheses.** `[HasDerivedCategory (SheafOfModules.{w} R)]` and
`[HasDerivedCategory AddCommGrpCat.{w}]` are what `rightDerivedDeltaFunctorOfEnoughInjectives`
needs; they are not required by the capstone of `AffineVanishing/Basic.lean` and appear here only
because the δ-functor is built through `D⁺`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u w

namespace DCAG.CohomologyVanishing

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat)
  [HasProducts.{u} AddCommGrpCat.{w}]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EnoughInjectives (SheafOfModules.{w} R)]
  [HasDerivedCategory (SheafOfModules.{w} R)]
  [HasDerivedCategory AddCommGrpCat.{w}]

/-- **The long exact cohomology sequence over an open `U`**, i.e. the first of the four gaps of
[Stacks, Tag 01EW]: the `ℕ`-indexed right derived δ-functor of `Γ(U, -)` has degree-zero part
`Γ(U, -)` and positive-degree parts the cohomology functors `Hⁿ(U, -)`. -/
noncomputable def isCohomologyDeltaFunctor_rightDerived (U : Opens X) :
    IsCohomologyDeltaFunctor R U
      (DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (secF R U)) where
  isoZero := Functor.rightDerivedZeroIsoSelf (secF R U)
  isoSucc _ := Iso.refl _

end DCAG.CohomologyVanishing
