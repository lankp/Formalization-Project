/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/SmallEtaleDerivedPullbackCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.Quot.LeftDerivedPullbackData
public import Preliminaries.CohomologyOfSheaves.Quot.DerivedPullbackSectionFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.KFlatPullbackOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.LerayForUnboundedGlobalSectionsOfToposHom
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# The pseudofunctoriality of the derived pullback on algebraic spaces

Stacks 08JX considers the functors `(g : T → B) ↦ H⁰(T, Lg^*K)` on the test schemes over an
algebraic space `B`.  Their restriction maps are derived inverse images read through the
composition comparison `L(f ≫ g)^* ≅ Lg^* ∘ Lf^*` of Stacks 0D6D, and their functor laws are the
coherence of that comparison.  This file constructs these data, the structure
`AlgebraicGeometry.Space.DerivedPullbackCoherence`.

## Main definitions

* `AlgebraicGeometry.Space.toposModulePullbackData` and
  `AlgebraicGeometry.Space.toposPullbackData`: the inverse image of `𝒪`-modules of Stacks 03LU,
  in the spelling of the direct-image adjunction and in the spelling the derived pullback is built
  from, as pullback pseudofunctor data.

## Implementation notes

The underived inverse image of the derived pullback is
`AlgebraicGeometry.RingedToposHom.toModulesHom` of the morphism of small étale ringed topoi,
while the coherences of Stacks 03LU are stated for
`AlgebraicGeometry.Space.modulePullback`, whose spelling goes through
`AlgebraicGeometry.RingedToposHom.toRingedToposModulesHom`.  The two are equal, and the coherent
datum is transported along that equality by `CategoryTheory.PullbackData.transport`.

The general instance `DCAG.Cohomology.SiteModules.moduleSheavesAbelian` is switched off: with
it in scope the abelian structure of the sheaves of modules is sought at a universe left
undetermined, which stalls elaboration of the localization functors.

## References

* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 0G7E](https://stacks.math.columbia.edu/tag/0G7E)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (IsKFlat)

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The sheaves of modules on the small étale ringed topos of an algebraic space, in the spelling
the derived pullback is built in. -/
abbrev toposModules (X : AlgebraicSpaces B S hS) : Type (u + 1) :=
  SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)

/-- The derived category of `𝒪`-modules on the small étale ringed topos of an algebraic space, in
the spelling the derived pullback is built in. -/
abbrev toposDerived (X : AlgebraicSpaces B S hS) : Type (u + 1) :=
  DerivedCategory (toposModules B S hS X)

/-- The inverse image of `𝒪`-modules along morphisms of algebraic spaces, with the comparisons of
Stacks 03LU, as a pullback pseudofunctor datum. -/
def toposModulePullbackData : PullbackData (AlgebraicSpaces B S hS) (toposModules B S hS) where
  pull f := modulePullback B S hS f
  idIso X := (modulePushforwardCoherence B S hS).modulePullbackIdIso X
  compIso f g := (modulePullbackCompIso B S hS f g).symm

variable {B S hS} in
/-- The inverse image of modules along the morphism of small étale ringed topoi, in the spelling
the derived pullback is built from, is the inverse image of modules of Stacks 03LU. -/
def toposPullbackModulesIso {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules ≅
      (toposModulePullbackData B S hS).pull f :=
  eqToIso (congrArg (fun h => h.pullbackModules)
    (RingedToposHom.toModulesHom_eq_toRingedToposModulesHom (smallEtaleRingedToposHom B S hS f)))

variable {B S hS} in
/-- The inverse image of modules along the morphism of small étale ringed topoi is additive, at
the universes of the small étale ringed topoi. -/
instance toposPullbackModules_additive {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules.Additive :=
  RingedToposHom.pullbackModules_additive (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

variable {B S hS} in
/-- The inverse image of modules is additive. -/
instance toposModulePullbackData_additive {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    ((toposModulePullbackData B S hS).pull f).Additive :=
  Functor.additive_of_iso (toposPullbackModulesIso f)

/-- The inverse image of `𝒪`-modules along the morphisms of small étale ringed topoi, with the
comparisons of Stacks 03LU, as a coherent pullback pseudofunctor datum. -/
abbrev toposPullbackData : PullbackData (AlgebraicSpaces B S hS) (toposModules B S hS) :=
  (toposModulePullbackData B S hS).transport
    (fun f => (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules)
    (fun f => toposPullbackModulesIso f)

variable {B S hS}

/-- The derived pullback is a left derived functor of the degreewise inverse image, with the
comparison of Stacks 06YY. -/
instance isLeftDerivedFunctor_smallEtaleDerivedModulePullback {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) :
    (smallEtaleDerivedModulePullback B S hS f).IsLeftDerivedFunctor
      (smallEtaleDerivedModulePullbackComparison B S hS f) (smallEtaleModuleQuasiIso B S hS Y) :=
  inferInstanceAs (((smallEtaleModulePullbackOnHomotopy B S hS f).totalLeftDerived
    DerivedCategory.Qh (smallEtaleModuleQuasiIso B S hS Y)).IsLeftDerivedFunctor
    ((smallEtaleModulePullbackOnHomotopy B S hS f).totalLeftDerivedCounit DerivedCategory.Qh
      (smallEtaleModuleQuasiIso B S hS Y)) (smallEtaleModuleQuasiIso B S hS Y))

end AlgebraicGeometry.Space
