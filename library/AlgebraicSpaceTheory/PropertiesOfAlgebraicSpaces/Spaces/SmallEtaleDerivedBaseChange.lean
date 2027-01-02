/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionOfToposHom
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison

/-!
# The derived direct image and the comparison of derived pullbacks around a square

Let `g' ≫ f = f' ≫ g` be a commutative square of algebraic spaces, with `f : X ⟶ Y` and
`g : Y' ⟶ Y`.

## Main definitions

* `AlgebraicGeometry.Space.derivedModulePushforward`: the derived direct image
  `Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)`.
* `AlgebraicGeometry.Space.smallEtaleDerivedAdjunction`: the adjunction `Lf^* ⊣ Rf_*`.
* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackCompIso`: the isomorphism
  `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`.
* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackSquareIso`: the isomorphism
  `Lg^* ⋙ Lf'^* ≅ Lf^* ⋙ L(g')^*` of the square.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 0DKH](https://stacks.math.columbia.edu/tag/0DKH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The modules on the small étale ringed topos of an algebraic space form a Grothendieck abelian
category. -/
instance isGrothendieckAbelian_smallEtaleRingedToposModules (X : AlgebraicSpaces B S hS) :
    IsGrothendieckAbelian.{u}
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedTopos B S hS X).O)) :=
  isGrothendieckAbelian_modules B S hS X.1 X.2

variable {X Y Z X' Y' : AlgebraicSpaces B S hS}

/-- The derived direct image `Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)` of a morphism `f : X ⟶ Y` of algebraic spaces:
that of the morphism of small étale ringed topoi of `f`. It is isomorphic to the right derived
functor `DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS f)` of the direct image of
modules, by `derivedModulePushforwardIsoTotalRightDerived`. An abbreviation, so that the results
on ringed topoi apply. -/
abbrev derivedModulePushforward (f : X ⟶ Y) :
    DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) :=
  DCAG.Cohomology.DerivedPushforward.derivedPushforward (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- The shift structure of `Rf_*`. -/
instance instCommShiftDerivedModulePushforward (f : X ⟶ Y) :
    (derivedModulePushforward B S hS f).CommShift ℤ :=
  (inferInstance : (DCAG.Cohomology.DerivedPushforward.derivedPushforward
    (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
      (smallEtaleRingedToposHom B S hS f)).CommShift ℤ)

/-- The adjunction `Lf^* ⊣ Rf_*` for a morphism of algebraic spaces. -/
def smallEtaleDerivedAdjunction (f : X ⟶ Y) :
    smallEtaleDerivedModulePullback B S hS f ⊣ derivedModulePushforward B S hS f :=
  derivedAdjunction (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS f)

/-- The pullback of modules along the composite of the morphisms of ringed topoi of `f` and `g` is
the pullback along the morphism of ringed topoi of `f ≫ g`. -/
def smallEtaleModulePullbackToposCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((smallEtaleRingedToposHom B S hS g).comp
        (smallEtaleRingedToposHom B S hS f)).toModulesHom.pullbackModules ≅
      (smallEtaleRingedToposHom B S hS (f ≫ g)).toModulesHom.pullbackModules :=
  RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g) ≪≫
    Functor.isoWhiskerRight (eqToIso (congrArg (fun h ↦ h.pullbackModules)
      (RingedToposHom.toModulesHom_eq_toRingedToposModulesHom
        (smallEtaleRingedToposHom B S hS g)))) _ ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (congrArg (fun h ↦ h.pullbackModules)
      (RingedToposHom.toModulesHom_eq_toRingedToposModulesHom
        (smallEtaleRingedToposHom B S hS f)))) ≪≫
    modulePullbackCompIso B S hS f g ≪≫
    eqToIso (congrArg (fun h ↦ h.pullbackModules)
      (RingedToposHom.toModulesHom_eq_toRingedToposModulesHom
        (smallEtaleRingedToposHom B S hS (f ≫ g)))).symm

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` for morphisms of algebraic spaces. -/
def smallEtaleDerivedPullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleDerivedModulePullback B S hS g ⋙ smallEtaleDerivedModulePullback B S hS f ≅
      smallEtaleDerivedModulePullback B S hS (f ≫ g) :=
  haveI : (pullbackOnHomotopy (RingedToposHom.comp (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (Z := smallEtaleRingedTopos B S hS Z)
      (smallEtaleRingedToposHom B S hS g)
      (smallEtaleRingedToposHom B S hS f))).HasLeftDerivedFunctor
      (quasiIsoTarget (Y := smallEtaleRingedTopos B S hS Z)) :=
    hasLeftDerivedFunctor_pullbackOnHomotopy (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Z) _
  DCAG.Cohomology.DerivedPullbackCompositionOfToposHom.derivedPullbackCompIso
      (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
      (Z := smallEtaleRingedTopos B S hS Z)
      (smallEtaleRingedToposHom B S hS f) (smallEtaleRingedToposHom B S hS g) ≪≫
    DCAG.Cohomology.DerivedPullbackCompositionOfToposHom.derivedPullbackIsoOfPullbackModulesIso
      (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Z)
      (φ := RingedToposHom.comp (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y) (Z := smallEtaleRingedTopos B S hS Z)
        (smallEtaleRingedToposHom B S hS g) (smallEtaleRingedToposHom B S hS f))
      (ψ := smallEtaleRingedToposHom B S hS (f ≫ g))
      (smallEtaleModulePullbackToposCompIso B S hS f g)

variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)

/-- The isomorphism `Lg^* ⋙ Lf'^* ≅ Lf^* ⋙ L(g')^*` for a commutative square of algebraic spaces:
both sides are the derived pullback along the diagonal of the square. -/
def smallEtaleDerivedPullbackSquareIso :
    smallEtaleDerivedModulePullback B S hS g ⋙ smallEtaleDerivedModulePullback B S hS f' ≅
      smallEtaleDerivedModulePullback B S hS f ⋙ smallEtaleDerivedModulePullback B S hS g' :=
  smallEtaleDerivedPullbackCompIso B S hS f' g ≪≫
    eqToIso (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDerivedModulePullback B S hS k) w.symm) ≪≫
    (smallEtaleDerivedPullbackCompIso B S hS g' f).symm

end AlgebraicGeometry.Space
