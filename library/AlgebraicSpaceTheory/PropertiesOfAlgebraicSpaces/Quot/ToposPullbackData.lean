/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/SmallEtaleDerivedPullbackCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.BaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.DerivedModulePullbacksExistence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import Preliminaries.DerivedCategories.Quot.LeftDerivedPullbackData
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison

/-!
# The pullback of modules on algebraic spaces, with its comparison isomorphisms

The pullback of modules along the morphisms of small étale ringed topoi, from which the derived
pullback is built, with its comparison isomorphisms for identities and composites.

## Main definitions

* `AlgebraicGeometry.Space.toposModulePullbackData`: the pullback
  `AlgebraicGeometry.Space.modulePullback` with these isomorphisms.
* `AlgebraicGeometry.Space.toposPullbackData`: the same for the pullback along the morphism of
  ringed topoi `AlgebraicGeometry.Space.smallEtaleRingedToposHom`.

## Implementation notes

The instance `SheafOfModules.instAbelian` is off, since it leaves a universe
undetermined.

## References

* [Stacks, Tags 03LU, 06YY and 0D6D]
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The modules on the small étale ringed topos of an algebraic space. -/
abbrev toposModules (X : AlgebraicSpaces B S hS) : Type (u + 1) :=
  SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)

/-- The derived category of the modules on the small étale ringed topos of an algebraic space. -/
abbrev toposDerived (X : AlgebraicSpaces B S hS) : Type (u + 1) :=
  DerivedCategory (toposModules B S hS X)

/-- The pullback of modules along morphisms of algebraic spaces, with its comparison isomorphisms
([Stacks, Tag 03LU]). -/
def toposModulePullbackData : PullbackData (AlgebraicSpaces B S hS) (toposModules B S hS) where
  pull f := modulePullback B S hS f
  idIso X := (modulePushforwardCoherence B S hS).modulePullbackIdIso X
  compIso f g := (modulePullbackCompIso B S hS f g).symm

variable {B S hS} in
/-- The pullback along the morphism of small étale ringed topoi is the pullback of modules. -/
def toposPullbackModulesIso {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules ≅
      (toposModulePullbackData B S hS).pull f :=
  eqToIso (congrArg (fun h ↦ h.pullbackModules)
    (RingedToposHom.toModulesHom_eq_toRingedToposModulesHom (smallEtaleRingedToposHom B S hS f)))

variable {B S hS} in
/-- The pullback along the morphism of small étale ringed topoi is additive. -/
instance toposPullbackModules_additive {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules.Additive :=
  RingedToposHom.pullbackModules_additive (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

variable {B S hS} in
/-- The pullback of modules is additive. -/
instance toposModulePullbackData_additive {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    ((toposModulePullbackData B S hS).pull f).Additive :=
  Functor.additive_of_iso (toposPullbackModulesIso f)

/-- The pullback of modules along the morphisms of small étale ringed topoi, with its comparison
isomorphisms. -/
abbrev toposPullbackData : PullbackData (AlgebraicSpaces B S hS) (toposModules B S hS) :=
  (toposModulePullbackData B S hS).transport
    (fun f ↦ (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules)
    (fun f ↦ toposPullbackModulesIso f)

variable {B S hS}

/-- The derived pullback is a left derived functor of the pullback of complexes
([Stacks, Tag 06YY]). -/
instance isLeftDerivedFunctor_smallEtaleDerivedModulePullback {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) :
    (smallEtaleDerivedModulePullback B S hS f).IsLeftDerivedFunctor
      (smallEtaleDerivedModulePullbackComparison B S hS f) (smallEtaleModuleQuasiIso B S hS Y) :=
  inferInstanceAs (((smallEtaleModulePullbackOnHomotopy B S hS f).totalLeftDerived
    DerivedCategory.Qh (smallEtaleModuleQuasiIso B S hS Y)).IsLeftDerivedFunctor
    ((smallEtaleModulePullbackOnHomotopy B S hS f).totalLeftDerivedCounit DerivedCategory.Qh
      (smallEtaleModuleQuasiIso B S hS Y)) (smallEtaleModuleQuasiIso B S hS Y))

end AlgebraicGeometry.Space
