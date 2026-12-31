/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/EnoughInjectives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sheaves of modules on a ringed space have enough injectives

The sheaves of modules on a ringed space form a Grothendieck abelian category, so there are enough
injectives.

## Implementation notes

The instances are stated for `structureSheafRing`, since instance search does not unfold it.
-/

@[expose] public section

open CategoryTheory

namespace RingedSpaceModuleAdjunction

universe u

/-- The sheaves of modules on a ringed space form a Grothendieck abelian category. -/
noncomputable instance isGrothendieckAbelian_sheafOfModules
    (X : AlgebraicGeometry.RingedSpace.{u, u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} (structureSheafRing X)) :=
  SheafOfModules.instIsGrothendieckAbelian (structureSheafRing X)

/-- The category of sheaves of modules on a ringed space has enough injectives. -/
@[sga "4½ Etat_0 6.2" "special case"]
noncomputable instance enoughInjectives_sheafOfModules
    (X : AlgebraicGeometry.RingedSpace.{u, u}) :
    EnoughInjectives (SheafOfModules.{u} (structureSheafRing X)) :=
  IsGrothendieckAbelian.enoughInjectives.{u}

end RingedSpaceModuleAdjunction
