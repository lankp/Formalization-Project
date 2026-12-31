/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.SheavesOnSpaces.RingedSpace.FlatModulePullback

/-!
# The base change map for flat morphisms, on bounded below complexes

Let `g' ≫ f = f' ≫ g` be a commutative square of ringed spaces, with `f : X ⟶ Y`, `f' : X' ⟶ Y'`,
`g : Y' ⟶ Y` and `g' : X' ⟶ X`. Suppose that `g` and `g'` are flat. There is a canonical morphism
`g^* Rf_* F ⟶ Rf'_* g'^* F`, natural in `F` in `D⁺(O_X)`.

## Main definitions

* `DCAG.Cohomology.FlatBaseChange.flatPullback`: the pullback along a flat morphism on bounded below
  derived categories.
* `DCAG.Cohomology.FlatBaseChange.baseChangeMap`: the base change map.

## References

* [Stacks Project, Tag 02N7](https://stacks.math.columbia.edu/tag/02N7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction

namespace DCAG.Cohomology.FlatBaseChange

attribute [local instance] HasDerivedCategory.standard

universe u

/-- The category of sheaves of modules on a ringed space has enough injectives. -/
@[sga "4½ Etat_0 6.2" "special case"]
theorem enoughInjectives_ringSheaf (X : RingedSpace.{u, u}) :
    EnoughInjectives (_root_.SheafOfModules.{u} (structureSheafRing X)) :=
  _root_.SheafOfModules.enoughInjectives_opens.{u, u, u} X.carrier (structureSheafRing X)

/-! ### Pullback along a flat morphism -/

section Pullback

variable {X Y : RingedSpace.{u, u}}
  [EnoughInjectives (_root_.SheafOfModules.{u} (structureSheafRing Y))]

/-- The pullback of sheaves of modules along a flat morphism of ringed spaces, on bounded below
derived categories. It is reducible since it only abbreviates a right derived functor. -/
abbrev flatPullback (g : X ⟶ Y) (_hg : AlgebraicGeometry.IsFlat g) :
    DerivedCategory.Plus (_root_.SheafOfModules.{u} (structureSheafRing Y)) ⥤
      DerivedCategory.Plus (_root_.SheafOfModules.{u} (structureSheafRing X)) :=
  (modulePullback g).rightDerivedFunctorPlus

/-- For a flat morphism of ringed spaces, the derived pullback of a bounded below complex is the
pullback in each degree. -/
def flatPullbackComparison (g : X ⟶ Y) (hg : AlgebraicGeometry.IsFlat g) :
    (modulePullback g).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.Qh ⋙ flatPullback g hg :=
  have := preservesFiniteLimits_modulePullback_of_isFlat g hg
  have := preservesFiniteColimits_modulePullback g
  have := DCAG.Cohomology.BaseChange.exactUnit_isIso (modulePullback g)
  asIso (modulePullback g).rightDerivedFunctorPlusUnith

end Pullback

/-! ### The base change map of a commutative square -/

section Square

variable {X X' S S' : RingedSpace.{u, u}}
  [EnoughInjectives (_root_.SheafOfModules.{u} (structureSheafRing X))]
  [EnoughInjectives (_root_.SheafOfModules.{u} (structureSheafRing X'))]
  [EnoughInjectives (_root_.SheafOfModules.{u} (structureSheafRing S))]
  (f : X ⟶ S) (f' : X' ⟶ S') (g : S' ⟶ S) (g' : X' ⟶ X) (comm : g' ≫ f = f' ≫ g)

/-- The isomorphism `g'_* f_* ≅ f'_* g_*` of a commutative square of ringed spaces. -/
def squarePushforwardIso :
    modulePushforward g' ⋙ modulePushforward f ≅
      modulePushforward f' ⋙ modulePushforward g :=
  RingedSpaceModuleAdjunction.modulePushforwardComp g' f ≪≫
    eqToIso (congrArg (modulePushforward (X := X') (Y := S)) comm) ≪≫
    (RingedSpaceModuleAdjunction.modulePushforwardComp f' g).symm

/-- The base change map `g^* f_* ⟶ f'_* g'^*` of sheaves of modules, for a commutative square of
ringed spaces. It is the mate of `squarePushforwardIso`. -/
def moduleBaseChange :
    modulePushforward f ⋙ modulePullback g ⟶
      modulePullback g' ⋙ modulePushforward f' :=
  DCAG.Cohomology.BaseChange.mate
    (modulePullbackPushforwardAdjunction g) (modulePullbackPushforwardAdjunction g')
    (modulePushforward f) (modulePushforward f') (squarePushforwardIso f f' g g' comm)

variable (hg : AlgebraicGeometry.IsFlat g) (hg' : AlgebraicGeometry.IsFlat g')

/-- The base change map `g^* Rf_* ⟶ Rf'_* g'^*` of functors on bounded below derived categories, for
a commutative square of ringed spaces with `g` and `g'` flat. See [Stacks, Tag 02N7]. -/
@[stacks 02N7 "base-change morphism"]
def baseChangeMap :
    (modulePushforward f).rightDerivedFunctorPlus ⋙ flatPullback g hg ⟶
      flatPullback g' hg' ⋙ (modulePushforward f').rightDerivedFunctorPlus :=
  DCAG.Cohomology.BaseChange.derived (modulePushforward f) (modulePushforward f')
    (modulePullback g) (modulePullback g') (moduleBaseChange f f' g g' comm)
    (flatPullbackComparison g hg)

end Square

end DCAG.Cohomology.FlatBaseChange

end
