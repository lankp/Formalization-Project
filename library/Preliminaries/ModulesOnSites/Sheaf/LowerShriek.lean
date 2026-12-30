/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LowerShriek.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE
import Preliminaries.Tags.StacksAttribute
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Lower shriek for modules

Let `u : C ⥤ D` be a continuous and cocontinuous functor of sites, let `g : Sh(C) ⥤ Sh(D)` be
the associated morphism of topoi, let `O_D` be a sheaf of rings on `D` and let
`O_C = g^{-1} O_D`, so that `g` is a morphism of ringed topoi with `g^* = g^{-1}`. The inverse
image `g^* : Mod(O_D) ⥤ Mod(O_C)` then has a left adjoint `g_! : Mod(O_C) ⥤ Mod(O_D)`, obtained
by sheafifying the lower shriek of the underlying presheaves of modules.

## Main definitions

* `DCAG.SheafOfModules.inverseImageRing`: `O_C = g^{-1} O_D`.

## Implementation notes

Cocontinuity of `u` is what makes restriction along `u` the inverse image of the morphism of
topoi `g`, rather than merely the direct image of a morphism of sites the other way: restriction
is left adjoint to `{}_s u = g_*` by `CategoryTheory.Functor.sheafAdjunctionCocontinuous`, and
by Stacks 00XR (1),
`CategoryTheory.Functor.sheafPullbackCocontinuousIsoSheafPushforwardContinuous`, it agrees with
`G ↦ (u^p G)^#`. So `inverseImageRing` is `g^{-1} O_D` and `inverseImage` is `g^* = g^{-1}` on
modules. Cocontinuity is carried as a hypothesis for that reason and is not used in the
construction: the adjunction needs only continuity of `u`, and for an arbitrary structure
morphism of sheaves of rings in place of the identity of `O_C` it is Stacks 03D7,
`SheafOfModules.pullbackPushforwardAdjunctionUnivLE`.

`O_C` and `g^*` are the sheaf of rings and the functor that
`DCAG.Cohomology.DerivedLowerShriek.inverseImageRing` and
`DCAG.Cohomology.DerivedLowerShriek.restrictionModules` name in the derived setting of Stacks
07AC, which carries the adjointness constructed here as a hypothesis.

The universes of the two sites, of their morphisms, of the sheaf of rings and of the module
sections are mutually independent, related only by `UnivLE` into the universe of the sections;
this is `SheafOfModules.pushforward_isRightAdjoint_of_univLE`.

## References

* [Stacks Project, Tag 0797](https://stacks.math.columbia.edu/tag/0797)
-/

@[expose] public noncomputable section

open CategoryTheory

universe v r v₁ u₁ v₂ u₂

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (u : C ⥤ D) [u.IsContinuous J K] (O : Sheaf K RingCat.{r})

/-- `O_C = g^{-1} O_D`, the restriction along `u` of a sheaf of rings on the target site. -/
@[sga "4 IV 14.1" "partial"]
abbrev inverseImageRing : Sheaf J RingCat.{r} :=
  (u.sheafPushforwardContinuous RingCat.{r} J K).obj O

/-- The identity of `O_C = g^{-1} O_D`, the structure morphism of sheaves of rings making the
morphism of topoi `g` a morphism of ringed topoi with `g^* = g^{-1}`. -/
abbrev structureMap : inverseImageRing J K u O ⟶ inverseImageRing J K u O := 𝟙 _

end DCAG.SheafOfModules

end
