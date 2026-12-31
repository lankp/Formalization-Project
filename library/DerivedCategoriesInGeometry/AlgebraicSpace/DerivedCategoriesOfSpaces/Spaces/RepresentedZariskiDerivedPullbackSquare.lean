/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiDerivedPullbackSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiPullbackSquare
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedZariskiDerivedEquivalence
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import SchemeTheory.PropertiesOfSchemes.ZariskiRingedToposHomModules

/-!
# The derived pullbacks of schemes and algebraic spaces commute with `ε^*`

Let `g : T' ⟶ T` be a morphism of schemes, `f` the morphism of algebraic spaces it represents and
`ε` the morphisms from the small étale to the Zariski ringed topoi. Then `ε ∘ f = g ∘ ε`, and the
derived pullbacks and direct images commute.

## Main definitions

* `AlgebraicGeometry.Space.representedZariskiPullbackModulesCompIso`: the isomorphism of pullbacks
  of modules.
* `AlgebraicGeometry.Space.representedZariskiToposDerivedPullbackCompIso`: `Lε^*` followed by `Lf^*`
  is `Lg^*` followed by `Lε^*`.
* `AlgebraicGeometry.Space.representedZariskiToposDerivedPushforwardCompIso`: `Rf_*` followed by
  `Rε_*` is `Rε_*` followed by `Rg_*`.

## References

* [Stacks Project, Tag 08GH](https://stacks.math.columbia.edu/tag/08GH)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {T' T : BigFppfOver B S hS}
  (g : T' ⟶ T)

/-- The composite `ε ∘ f` of morphisms of ringed topoi. -/
abbrev representedZariskiCompSmallEtaleHom :
    RingedToposHom (smallEtaleRingedTopos B S hS (representedSpace T'))
      (representedScheme B S hS T).zariskiRingedTopos :=
  RingedToposHom.comp (X := smallEtaleRingedTopos B S hS (representedSpace T'))
    (Y := smallEtaleRingedTopos B S hS (representedSpace T))
    (Z := (representedScheme B S hS T).zariskiRingedTopos)
    (representedZariskiRingedToposHom B S hS T)
    (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g))

/-- The composite `g ∘ ε` of morphisms of ringed topoi. -/
abbrev zariskiCompRepresentedZariskiHom :
    RingedToposHom (smallEtaleRingedTopos B S hS (representedSpace T'))
      (representedScheme B S hS T).zariskiRingedTopos :=
  RingedToposHom.comp (X := smallEtaleRingedTopos B S hS (representedSpace T'))
    (Y := (representedScheme B S hS T').zariskiRingedTopos)
    (Z := (representedScheme B S hS T).zariskiRingedTopos)
    (B.inclusion.map g.left).zariskiRingedToposHom
    (representedZariskiRingedToposHom B S hS T')

/-- The pullbacks of modules along `ε ∘ f` and `g ∘ ε` are isomorphic. -/
def representedZariskiPullbackModulesCompIso :
    DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS (representedSpace T'))
        (Y := (representedScheme B S hS T).zariskiRingedTopos)
        (representedZariskiCompSmallEtaleHom B S hS g).toModulesHom ≅
      DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS (representedSpace T'))
        (Y := (representedScheme B S hS T).zariskiRingedTopos)
        (zariskiCompRepresentedZariskiHom B S hS g).toModulesHom :=
  RingedToposHom.pullbackModulesCompIso
      (X := smallEtaleRingedTopos B S hS (representedSpace T'))
      (Y := smallEtaleRingedTopos B S hS (representedSpace T))
      (Z := (representedScheme B S hS T).zariskiRingedTopos)
      (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g))
      (representedZariskiRingedToposHom B S hS T) ≪≫
    Functor.isoWhiskerLeft _
      (pullbackModulesIsoModulePullback B S hS (representedSpaceMap B S hS g)) ≪≫
    representedZariskiModulePullbackCompIso B S hS g ≪≫
    Functor.isoWhiskerRight
      (B.inclusion.map g.left).zariskiPullbackModulesIsoSchemeModules.symm _ ≪≫
    (RingedToposHom.pullbackModulesCompIso
      (X := smallEtaleRingedTopos B S hS (representedSpace T'))
      (Y := (representedScheme B S hS T').zariskiRingedTopos)
      (Z := (representedScheme B S hS T).zariskiRingedTopos)
      (representedZariskiRingedToposHom B S hS T')
      (B.inclusion.map g.left).zariskiRingedToposHom).symm

section Derived

attribute [local instance 10000] HasDerivedCategory.standard

/-- The derived pullback along the morphism of Zariski ringed topoi of `g` exists. -/
instance hasLeftDerivedFunctor_pullbackOnHomotopy_representedSchemeMap :
    (pullbackOnHomotopy
      (X := (representedScheme B S hS T').zariskiRingedTopos)
      (Y := (representedScheme B S hS T).zariskiRingedTopos)
      (B.inclusion.map g.left).zariskiRingedToposHom).HasLeftDerivedFunctor
      (quasiIsoTarget
        (Y := (representedScheme B S hS T).zariskiRingedTopos)) :=
  hasLeftDerivedFunctor_pullbackOnHomotopy
    (X := (representedScheme B S hS T').zariskiRingedTopos)
    (Y := (representedScheme B S hS T).zariskiRingedTopos)
    (B.inclusion.map g.left).zariskiRingedToposHom

/-- The derived pullback along `ε ∘ f` exists. -/
instance hasLeftDerivedFunctor_pullbackOnHomotopy_representedZariskiCompSmallEtaleHom :
    (pullbackOnHomotopy (X := smallEtaleRingedTopos B S hS (representedSpace T'))
      (Y := (representedScheme B S hS T).zariskiRingedTopos)
      (representedZariskiCompSmallEtaleHom B S hS g)).HasLeftDerivedFunctor
      (quasiIsoTarget
        (Y := (representedScheme B S hS T).zariskiRingedTopos)) :=
  hasLeftDerivedFunctor_pullbackOnHomotopy
    (X := smallEtaleRingedTopos B S hS (representedSpace T'))
    (Y := (representedScheme B S hS T).zariskiRingedTopos)
    (representedZariskiCompSmallEtaleHom B S hS g)

/-- The derived pullback along `g ∘ ε` exists. -/
instance hasLeftDerivedFunctor_pullbackOnHomotopy_zariskiCompRepresentedZariskiHom :
    (pullbackOnHomotopy (X := smallEtaleRingedTopos B S hS (representedSpace T'))
      (Y := (representedScheme B S hS T).zariskiRingedTopos)
      (zariskiCompRepresentedZariskiHom B S hS g)).HasLeftDerivedFunctor
      (quasiIsoTarget
        (Y := (representedScheme B S hS T).zariskiRingedTopos)) :=
  hasLeftDerivedFunctor_pullbackOnHomotopy
    (X := smallEtaleRingedTopos B S hS (representedSpace T'))
    (Y := (representedScheme B S hS T).zariskiRingedTopos)
    (zariskiCompRepresentedZariskiHom B S hS g)

/-- The derived pullbacks along `ε ∘ f` and `g ∘ ε` are isomorphic. -/
def representedZariskiCompDerivedPullbackIso :
    derivedPullback (X := smallEtaleRingedTopos B S hS (representedSpace T'))
        (Y := (representedScheme B S hS T).zariskiRingedTopos)
        (representedZariskiCompSmallEtaleHom B S hS g) ≅
      derivedPullback (X := smallEtaleRingedTopos B S hS (representedSpace T'))
        (Y := (representedScheme B S hS T).zariskiRingedTopos)
        (zariskiCompRepresentedZariskiHom B S hS g) :=
  derivedPullbackIsoOfPullbackModulesIso
    (X := smallEtaleRingedTopos B S hS (representedSpace T'))
    (Y := (representedScheme B S hS T).zariskiRingedTopos)
    (representedZariskiPullbackModulesCompIso B S hS g)

/-- The functor `Lε^*` followed by `Lf^*` is `L(ε ∘ f)^*`. -/
def representedZariskiCompSmallEtaleDerivedPullbackIso :
    representedZariskiDerivedPullback B S hS T ⋙
        smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g) ≅
      derivedPullback (X := smallEtaleRingedTopos B S hS (representedSpace T'))
        (Y := (representedScheme B S hS T).zariskiRingedTopos)
        (representedZariskiCompSmallEtaleHom B S hS g) :=
  derivedPullbackCompIso
      (X := smallEtaleRingedTopos B S hS (representedSpace T'))
      (Y := smallEtaleRingedTopos B S hS (representedSpace T))
      (Z := (representedScheme B S hS T).zariskiRingedTopos)
      (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g))
      (representedZariskiRingedToposHom B S hS T)

/-- The functor `Lg^*` followed by `Lε^*` is `L(g ∘ ε)^*`. -/
def zariskiCompRepresentedZariskiDerivedPullbackIso :
    derivedPullback
          (X := (representedScheme B S hS T').zariskiRingedTopos)
          (Y := (representedScheme B S hS T).zariskiRingedTopos)
          (B.inclusion.map g.left).zariskiRingedToposHom ⋙
        representedZariskiDerivedPullback B S hS T' ≅
      derivedPullback (X := smallEtaleRingedTopos B S hS (representedSpace T'))
        (Y := (representedScheme B S hS T).zariskiRingedTopos)
        (zariskiCompRepresentedZariskiHom B S hS g) :=
  derivedPullbackCompIso
      (X := smallEtaleRingedTopos B S hS (representedSpace T'))
      (Y := (representedScheme B S hS T').zariskiRingedTopos)
      (Z := (representedScheme B S hS T).zariskiRingedTopos)
      (representedZariskiRingedToposHom B S hS T')
      (B.inclusion.map g.left).zariskiRingedToposHom

/-- The functor `Lε^*` followed by `Lf^*` is `Lg^*` followed by `Lε^*`. -/
def representedZariskiToposDerivedPullbackCompIso :
    representedZariskiDerivedPullback B S hS T ⋙
        smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g) ≅
      derivedPullback
          (X := (representedScheme B S hS T').zariskiRingedTopos)
          (Y := (representedScheme B S hS T).zariskiRingedTopos)
          (B.inclusion.map g.left).zariskiRingedToposHom ⋙
        representedZariskiDerivedPullback B S hS T' :=
  representedZariskiCompSmallEtaleDerivedPullbackIso B S hS g ≪≫
    representedZariskiCompDerivedPullbackIso B S hS g ≪≫
    (zariskiCompRepresentedZariskiDerivedPullbackIso B S hS g).symm

/-- The functor `Rf_*` followed by `Rε_*` is `Rε_*` followed by `Rg_*`. -/
def representedZariskiToposDerivedPushforwardCompIso :
    DCAG.Cohomology.DerivedPushforward.derivedPushforward
        (X := smallEtaleRingedTopos B S hS (representedSpace T'))
        (Y := smallEtaleRingedTopos B S hS (representedSpace T))
        (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g)) ⋙
        representedZariskiDerivedPushforward B S hS T ≅
      representedZariskiDerivedPushforward B S hS T' ⋙
        DCAG.Cohomology.DerivedPushforward.derivedPushforward
          (X := (representedScheme B S hS T').zariskiRingedTopos)
          (Y := (representedScheme B S hS T).zariskiRingedTopos)
          (B.inclusion.map g.left).zariskiRingedToposHom :=
  conjugateIsoEquiv
    ((representedZariskiDerivedAdjunction B S hS T).comp
      (smallEtaleDerivedModuleAdjunction B S hS (representedSpaceMap B S hS g)))
    ((derivedAdjunction
        (X := (representedScheme B S hS T').zariskiRingedTopos)
        (Y := (representedScheme B S hS T).zariskiRingedTopos)
        (B.inclusion.map g.left).zariskiRingedToposHom).comp
      (representedZariskiDerivedAdjunction B S hS T'))
    (representedZariskiToposDerivedPullbackCompIso B S hS g).symm

end Derived

end AlgebraicGeometry.Space
