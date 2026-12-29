/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Bridge/SchemeBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.ClosedQuotient
public import Preliminaries.SheavesOfModules.Bridge.EssentialImage
import Preliminaries.Tags.StacksAttribute

/-!
# Tag 08KS for a closed quotient morphism, and for a closed immersion of schemes

`DCAG.ClosedImmersionPushforward.modulePushforward_fullyFaithful` and
`DCAG.ClosedImmersionPushforward.modulePushforward_essImage_iff_kernelIdeal_annihilates` are stated
for a bare
morphism of ringed spaces carrying the two hypotheses of Stacks Situation 17.6.1. This file
instantiates them twice: at
`RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`, which bundles exactly those
two hypotheses, and at a closed immersion of schemes, which is where the consumers live.

## Main results

* `DCAG.ClosedImmersionPushforward.ClosedQuotient.modulePushforward_full`,
  `DCAG.ClosedImmersionPushforward.ClosedQuotient.modulePushforward_faithful`,
  `DCAG.ClosedImmersionPushforward.ClosedQuotient.modulePushforward_essImage_iff`: the three
  statements for a
  bundled closed quotient morphism of ringed spaces.
* `DCAG.ClosedImmersionPushforward.full_pushforward_of_isClosedImmersion` and
  `DCAG.ClosedImmersionPushforward.faithful_pushforward_of_isClosedImmersion`: for a closed
  immersion of
  schemes, `i_* : Mod(𝒪_Z) ⥤ Mod(𝒪_X)` is full and faithful, as instances.

## Implementation notes

**The level change is definitional.** The two ingredients
are `DCAG.SchemeCohomology.modulePushforward_hom`, which says
`RingedSpaceModuleAdjunction.modulePushforward (f.toLRSHom.toShHom) = Scheme.Modules.pushforward f`
by `rfl`, and `DCAG.SchemeCohomology.ringSheaf_ringedSpace`, likewise `rfl`. So no comparison
isomorphism and no transport is needed: the scheme-level statements below are the ringed-space
ones read at a different spelling. In particular there is no need for the route through the
*topos*-level Tag 08M3 (`AlgebraicGeometry.ClosedRingedImmersion`); identifying
`AlgebraicGeometry.RingedToposHom.pushforwardModules` with `Scheme.Modules.pushforward` is not
required, because 08KS's own ringed-space statement is proved directly.

Everything is *also* stated over `SheafOfModules.pushforward i.toRingCatSheafHom`, which is
what `Scheme.Modules.pushforward i` is defined to be. `Scheme.Modules` is a `def`, so an
instance about the wrapper is invisible to search through it, and the consumers state their
arrows over the unwrapped category for that reason — see the implementation notes of
`DCAG.RegularSectionSequence`. Supplying both spellings costs two lines and spares callers
the mismatch.

The two hypotheses are discharged by
`DCAG.AlgebraicGeometry.ClosedImmersion.isClosedEmbedding_base_toShHom` and
`DCAG.AlgebraicGeometry.ClosedImmersion.isLocallySurjective_c_toShHom`.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.ClosedImmersionPushforward

/-! ### A bundled closed quotient morphism of ringed spaces -/

namespace ClosedQuotient

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- Pushforward of modules along a closed quotient morphism of ringed spaces is full. -/
instance modulePushforward_full : (modulePushforward S.i).Full :=
  DCAG.ClosedImmersionPushforward.modulePushforward_full S.i S.isClosedEmbedding
    S.isLocallySurjective

/-- Pushforward of modules along a closed quotient morphism of ringed spaces is faithful. -/
instance modulePushforward_faithful : (modulePushforward S.i).Faithful :=
  DCAG.ClosedImmersionPushforward.modulePushforward_faithful S.i S.isClosedEmbedding
    S.isLocallySurjective

/-- **Stacks Project, Tag 08KS.** For a closed quotient morphism of ringed spaces, the essential
image of pushforward of modules is the modules annihilated by the kernel ideal. -/
theorem modulePushforward_essImage_iff (G : SheafOfModules.{u} (structureSheafRing S.X)) :
    (modulePushforward S.i).essImage G ↔
      ∀ (U : Opens S.X) (a : (structureSheafRing S.X).obj.obj (op U)),
        a ∈ S.kernelIdeal U → ∀ m : G.val.obj (op U), a • m = 0 :=
  DCAG.ClosedImmersionPushforward.modulePushforward_essImage_iff_kernelIdeal_annihilates S.i
    S.isClosedEmbedding S.isLocallySurjective G

end ClosedQuotient

/-! ### A closed immersion of schemes -/

section Scheme

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]

/-- **Stacks Project, Tag 08KS.** Pushforward of modules along a closed immersion of schemes is
full. -/
instance full_pushforward_of_isClosedImmersion :
    (SheafOfModules.pushforward.{u} i.toRingCatSheafHom).Full :=
  modulePushforward_full i.toLRSHom.toShHom
    (DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom i)
    (DCAG.ClosedImmersion.isLocallySurjective_c_toShHom i)

/-- **Stacks Project, Tag 08KS.** Pushforward of modules along a closed immersion of schemes is
faithful. -/
instance faithful_pushforward_of_isClosedImmersion :
    (SheafOfModules.pushforward.{u} i.toRingCatSheafHom).Faithful :=
  modulePushforward_faithful i.toLRSHom.toShHom
    (DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom i)
    (DCAG.ClosedImmersion.isLocallySurjective_c_toShHom i)

/-- Pushforward of modules along a closed immersion of schemes is full, in the
`AlgebraicGeometry.Scheme.Modules` spelling. -/
instance full_schemeModulesPushforward_of_isClosedImmersion :
    (Scheme.Modules.pushforward i).Full :=
  inferInstanceAs (SheafOfModules.pushforward.{u} i.toRingCatSheafHom).Full

/-- Pushforward of modules along a closed immersion of schemes is faithful, in the
`AlgebraicGeometry.Scheme.Modules` spelling. -/
instance faithful_schemeModulesPushforward_of_isClosedImmersion :
    (Scheme.Modules.pushforward i).Faithful :=
  inferInstanceAs (SheafOfModules.pushforward.{u} i.toRingCatSheafHom).Faithful

end Scheme

end DCAG.ClosedImmersionPushforward
