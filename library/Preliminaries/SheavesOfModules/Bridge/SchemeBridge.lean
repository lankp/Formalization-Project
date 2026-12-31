/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Bridge/SchemeBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Bridge.EssentialImage
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import Preliminaries.SheavesOnSpaces.Functors.Module.ExactSupportSections

/-!
# Direct images of modules along closed immersions

## Main results

* `DCAG.ClosedImmersionPushforward.ClosedQuotient.modulePushforward_full`: the direct image of
  modules along a closed quotient morphism of ringed spaces is full.
* `DCAG.ClosedImmersionPushforward.ClosedQuotient.modulePushforward_faithful`: the direct image of
  modules along a closed quotient morphism of ringed spaces is faithful.
* `DCAG.ClosedImmersionPushforward.ClosedQuotient.modulePushforward_essImage_iff`: a module is a
  direct image along a closed quotient morphism of ringed spaces if and only if the kernel ideal
  annihilates it.
* `DCAG.ClosedImmersionPushforward.full_pushforward_of_isClosedImmersion`: the direct image of
  modules along a closed immersion of schemes is full.
* `DCAG.ClosedImmersionPushforward.faithful_pushforward_of_isClosedImmersion`: the direct image of
  modules along a closed immersion of schemes is faithful.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.ClosedImmersionPushforward

/-! ### A bundled closed quotient morphism of ringed spaces -/

namespace ClosedQuotient

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- The direct image of modules along a closed quotient morphism of ringed spaces is full. -/
instance modulePushforward_full : (modulePushforward S.i).Full :=
  DCAG.ClosedImmersionPushforward.modulePushforward_full S.i S.isClosedEmbedding
    S.isLocallySurjective

/-- The direct image of modules along a closed quotient morphism of ringed spaces is faithful. -/
instance modulePushforward_faithful : (modulePushforward S.i).Faithful :=
  DCAG.ClosedImmersionPushforward.modulePushforward_faithful S.i S.isClosedEmbedding
    S.isLocallySurjective

/-- A module is a direct image along a closed quotient morphism of ringed spaces if and only if the
kernel ideal annihilates it. -/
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

/-- The direct image of modules along a closed immersion of schemes is full. -/
instance full_pushforward_of_isClosedImmersion :
    (SheafOfModules.pushforward.{u} i.toRingCatSheafHom).Full :=
  modulePushforward_full i.toLRSHom.toShHom
    (DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom i)
    (DCAG.ClosedImmersion.isLocallySurjective_c_toShHom i)

/-- The direct image of modules along a closed immersion of schemes is faithful. -/
instance faithful_pushforward_of_isClosedImmersion :
    (SheafOfModules.pushforward.{u} i.toRingCatSheafHom).Faithful :=
  modulePushforward_faithful i.toLRSHom.toShHom
    (DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom i)
    (DCAG.ClosedImmersion.isLocallySurjective_c_toShHom i)

/-- The direct image of modules along a closed immersion of schemes is full, for
`Scheme.Modules.pushforward`. -/
instance full_schemeModulesPushforward_of_isClosedImmersion :
    (Scheme.Modules.pushforward i).Full :=
  inferInstanceAs (SheafOfModules.pushforward.{u} i.toRingCatSheafHom).Full

/-- The direct image of modules along a closed immersion of schemes is faithful, for
`Scheme.Modules.pushforward`. -/
instance faithful_schemeModulesPushforward_of_isClosedImmersion :
    (Scheme.Modules.pushforward i).Faithful :=
  inferInstanceAs (SheafOfModules.pushforward.{u} i.toRingCatSheafHom).Faithful

end Scheme

end DCAG.ClosedImmersionPushforward
