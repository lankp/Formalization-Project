/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pullback and pushforward of sheaves of modules for the tensor product

The pullback and the pushforward along a morphism of ringed spaces, for the sheaf of rings
`DCAG.SheafOfModules.Tensor.ringSheaf`, over which tensor products and K-flatness are defined.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace DCAG.KFlat

universe u

/-- Pullback of sheaves of modules along a morphism of ringed spaces, `f^* : Mod(𝒪_Y) ⥤
Mod(𝒪_X)`, with its type written over `DCAG.SheafOfModules.Tensor.ringSheaf` rather than over
`structureSheafRing`. -/
@[ega "IV 2.1.4"]
def modulePullback {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf) ⥤
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf) :=
  RingedSpaceModuleAdjunction.modulePullback f

/-- `DCAG.KFlat.modulePullback f` is `RingedSpaceModuleAdjunction.modulePullback f`. -/
theorem modulePullback_eq_modulePullback {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    modulePullback f = RingedSpaceModuleAdjunction.modulePullback f :=
  rfl

/-- The functor `f^*` is additive. -/
instance modulePullback_additive {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    (modulePullback f).Additive :=
  inferInstanceAs (RingedSpaceModuleAdjunction.modulePullback f).Additive

/-- Pushforward of sheaves of modules along a morphism of ringed spaces, `f_* : Mod(𝒪_X) ⥤
Mod(𝒪_Y)`, with its type written over `DCAG.SheafOfModules.Tensor.ringSheaf` rather than over
`structureSheafRing`. -/
def modulePushforward {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf) ⥤
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf) :=
  RingedSpaceModuleAdjunction.modulePushforward f

/-- The functor `f_*` is additive. -/
instance modulePushforward_additive {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) :
    (modulePushforward f).Additive :=
  inferInstanceAs (RingedSpaceModuleAdjunction.modulePushforward f).Additive

end DCAG.KFlat

end
