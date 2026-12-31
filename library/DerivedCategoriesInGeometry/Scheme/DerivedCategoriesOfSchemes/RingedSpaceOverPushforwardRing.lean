/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/RingedSpaceOverPushforwardRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPushforwardOverPushforwardRing
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOfSheaves.SheafedSpaceLimits.ConeLiftAndBasePushforward

/-!
# The morphism of ringed spaces `(X, 𝒪_X) ⟶ (S, f_* 𝒪_X)`, and `Φ` as its derived pushforward

Let `f : X ⟶ S` be a morphism of schemes.  The space `S` carrying the sheaf of rings `f_* 𝒪_X`
is a ringed space, and `f` itself is a morphism of ringed spaces
`g : (X, 𝒪_X) ⟶ (S, f_* 𝒪_X)`: the continuous map is `f.base`, and the structure map
`f_* 𝒪_X ⟶ g_* 𝒪_X` is the identity, there being nothing to say, since `g_* 𝒪_X` *is*
`f_* 𝒪_X`.

This file builds `g` and identifies
`DCAG.AlgebraicGeometry.DerivedAffinePushforward.derivedPushforwardOverRing`, the functor `Φ`
of [Stacks, Tag 0AVW], with the derived pushforward `Rg_*` of
`library/Preliminaries/CohomologyOfSheaves/DerivedPushforward/PullbackPushforwardAdjunction.lean`.

## Main definitions

* `DCAG.AlgebraicGeometry.DerivedAffinePushforward.pushforwardStructureSpace` — the ringed
  space `(S, f_* 𝒪_X)`.
* `DCAG.AlgebraicGeometry.DerivedAffinePushforward.toPushforwardStructureSpace` — the
  morphism of ringed spaces `g : (X, 𝒪_X) ⟶ (S, f_* 𝒪_X)`.

## Implementation notes

*Everything here is `rfl`, and that is the result.*  What this file removes is the belief that
`Φ`, built in
`Scheme/DerivedCategoriesOfSchemes/DerivedPushforwardOverPushforwardRing.lean`
as a total right derived functor in its own right, is only *isomorphic* to a derived pushforward
along a morphism of ringed spaces, so that the derived machinery available for the latter would
have to be transported across an isomorphism.  It is not: with `g` taken to be
`DCAG.Cohomology.SpectralLimit.SheafedSpaceLimit.pushMor`, the identity-structure-map morphism
from a sheafed space into the pushforward of its own sheaf, the two degreewise direct images are
the *same functor*, hence so are the two total right derived functors and their comparison maps.
The isomorphism recorded below is `Iso.refl`, and it exists only because that is the shape a
consumer of a natural isomorphism asks for.

What this buys is that the derived pullback and the derived adjunction
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackPushforwardAdjunction` apply
to `Φ` with no transport: an adjunction `Lg^* ⊣ Rg_*` *is* an adjunction `Lg^* ⊣ Φ`.  It does
not by itself settle the first clause of [Stacks, Tag 0AVW], that `Φ` is an equivalence onto
`D_QCoh(f_* 𝒪_X)`.  Two things once named here as unavailable for that clause now hold:
`g` is flat, hence `g^*` is exact and no resolving datum for `Lg^*` is asked for
(`DCAG.AlgebraicGeometry.DerivedAffinePushforward.isFlat_toPushforwardStructureSpace`), and
[Stacks, Tag 01BG] for `g^*` is
`DCAG.AlgebraicGeometry.AffineQcohEquivalence.isQuasicoherent_pullbackModules`.  Both are
assembled in
`Scheme/DerivedCategoriesOfSchemes/FlatOverPushforwardRing.lean`.

*The two derived-category models have to be carried across a spelling seam.*  `Rg_*` takes its
models at `structureSheafRing` of the two ringed spaces, whereas `Φ` takes them at
`AlgebraicGeometry.Scheme.ringCatSheaf` and at
`DCAG.AlgebraicGeometry.AffineQcohPushforward.pushforwardRing`.  The spellings are equal by
`rfl`, but their discrimination keys differ — `ringCatSheaf` is an `abbrev` and unfolds, while
`structureSheafRing` is semireducible and stays folded — so instance search crosses neither way on
its own.  Worse than failing, it succeeds wrongly: `SheafOfModules.hasDerivedCategory` of
`library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean` is a *global*
`HasDerivedCategory.{u}`
instance that does match the `structureSheafRing` spelling, so a bare `Rg_*` written beside `Φ`
silently acquires the locally small model and then fails to meet `Φ` with a universe mismatch
rather than with a missing instance.  Two devices handle this.
`derivedPushforwardStructureSpaceHom` is `Rg_*` with `Φ`'s own two instances passed by hand, and it
is what the statements below use, so they cannot be quietly specialized to one model.  The two
`scoped instance`s `hasDerivedCategory_ringSheaf_toRingedSpace` and
`hasDerivedCategory_ringSheaf_pushforwardStructureSpace` close the seam for a consumer, who may
then write `derivedPullback (toPushforwardStructureSpace f)` and
`derivedPullbackPushforwardAdjunction (toPushforwardStructureSpace f) _ _ _` against `Φ`'s models
with no plumbing; `derivedPushforward_eq_derivedPushforwardStructureSpaceHom` is the check that the
two devices agree, and is what would break were the bridges to stop firing.

## References

* [Stacks Project, Tag 0AVW](https://stacks.math.columbia.edu/tag/0AVW)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.AffineQcohPushforward
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward derivedPushforwardUnit)
open DCAG.Cohomology.SpectralLimit.SheafedSpaceLimit (pushSpace pushMor)

universe u w

namespace DCAG.AlgebraicGeometry.DerivedAffinePushforward

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### The ringed space `(S, f_* 𝒪_X)` and the morphism `g` -/

/-- **The ringed space `(S, f_* 𝒪_X)`**: the space underlying the target of `f`, carrying the
direct image of the structure sheaf of the source. -/
abbrev pushforwardStructureSpace : RingedSpace.{u, u} :=
  pushSpace X.toRingedSpace f.base

/-- **The morphism of ringed spaces `g : (X, 𝒪_X) ⟶ (S, f_* 𝒪_X)`** underlying a morphism of
schemes `f : X ⟶ S`: the continuous map is `f.base`, and the structure map
`f_* 𝒪_X ⟶ g_* 𝒪_X` is the identity, the target being the source. -/
abbrev toPushforwardStructureSpace : X.toRingedSpace ⟶ pushforwardStructureSpace f :=
  pushMor X.toRingedSpace f.base

/-! ### The derived categories across the two spellings of the sheaves of rings -/

/-- A chosen derived category of `𝒪_X`-modules, read at the `structureSheafRing` spelling of the
sheaf of rings that the ringed-space API uses; it is the same category. -/
scoped instance hasDerivedCategory_ringSheaf_toRingedSpace (Z : Scheme.{u})
    [h : HasDerivedCategory.{w} (SheafOfModules.{u} Z.ringCatSheaf)] :
    HasDerivedCategory.{w} (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) :=
  h

/-- A chosen derived category of `f_* 𝒪_X`-modules, read at the `structureSheafRing` spelling of
the sheaf of rings of `(S, f_* 𝒪_X)`. -/
scoped instance hasDerivedCategory_ringSheaf_pushforwardStructureSpace
    [h : HasDerivedCategory.{w} (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))] :
    HasDerivedCategory.{w}
      (SheafOfModules.{u} (structureSheafRing (pushforwardStructureSpace f))) :=
  h

end DCAG.AlgebraicGeometry.DerivedAffinePushforward

end
