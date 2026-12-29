/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTransport
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionOfToposHom
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModulesComparison

/-!
# The derived base change map for a commutative square of algebraic spaces

Let

```
X' --g'--> X
|          |
f'         f
v          v
Y' --g---> Y
```

be a commutative square of algebraic spaces over a scheme `S`. This file constructs the derived
direct image `Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)` together with its adjunction `Lf^* ⊣ Rf_*`
(Stacks 07A6), the composition isomorphism `Lf^* ∘ Lg^* ≅ L(g ∘ f)^*` of derived pullbacks
along morphisms of algebraic spaces (Stacks 0D6D), and the canonical base change map

`Lg^* Rf_* K ⟶ Rf'_* L(g')^* K`,

the mate under the two derived adjunctions of the comparison `Lg^* ⋙ Lf'^* ≅ Lf^* ⋙ L(g')^*`
of the two iterated derived pullbacks around the square. This is the base change map that
Stacks 0DKH and 08JQ assert to be an isomorphism under their hypotheses.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePushforward`: `Rf_*`.
* `AlgebraicGeometry.Space.smallEtaleDerivedAdjunction`: `Lf^* ⊣ Rf_*`.
* `AlgebraicGeometry.Space.smallEtaleModulePullbackToposCompIso`: the degreewise pullback along
  the composite of the morphisms of ringed topoi is the pullback along the morphism of ringed
  topoi of the composite.
* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackCompIso`: `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`.
* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackSquareIso`: the comparison of the two
  iterated derived pullbacks around a commutative square.

## Implementation notes

The morphism of small étale ringed topoi attached to a composite of morphisms of algebraic
spaces is not the composite of the two morphisms of ringed topoi; their pullbacks of modules are
canonically isomorphic (Stacks 03LU, `AlgebraicGeometry.Space.modulePullbackCompIso`), and the
derived pullbacks are compared through
`DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackIsoOfIso`.

`Rf_*` is the derived direct image of the morphism of small étale ringed topoi of `f`, the
right adjoint of `Lf^*` of Stacks 07A6 for a morphism of ringed topoi.

The base change map of Stacks 08HY is defined for ringed spaces; this is the same construction
for algebraic spaces.

## References

* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 0DKH](https://stacks.math.columbia.edu/tag/0DKH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance]
  DCAG.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Sheaves of modules on the small étale ringed topos of an algebraic space form a Grothendieck
abelian category at the universe of the structure rings, in the spelling the derived direct
image of a morphism of ringed topoi asks for. -/
instance isGrothendieckAbelian_smallEtaleRingedToposModules (X : AlgebraicSpaces B S hS) :
    IsGrothendieckAbelian.{u}
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedTopos B S hS X).O)) :=
  isGrothendieckAbelian_modules B S hS X.1 X.2

variable {X Y Z X' Y' : AlgebraicSpaces B S hS}

/-- **The derived direct image `Rf_*`** along a morphism of algebraic spaces: the total right
derived functor of the degreewise direct image of the morphism of small étale ringed topoi. -/
abbrev smallEtaleDerivedModulePushforward (f : X ⟶ Y) :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) :=
  DCAG.Cohomology.DerivedPushforward.derivedPushforward (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- **Stacks 07A6 for a morphism of algebraic spaces**: `Lf^* ⊣ Rf_*`. -/
def smallEtaleDerivedAdjunction (f : X ⟶ Y) :
    smallEtaleDerivedModulePullback B S hS f ⊣ smallEtaleDerivedModulePushforward B S hS f :=
  derivedAdjunction (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS f)

/-- The degreewise pullback of modules along the composite of the morphisms of small étale ringed
topoi of `f` and `g` is the degreewise pullback along the morphism of ringed topoi of `f ≫ g`:
the strict compositor of Stacks 03D6 followed by the composition comparison of Stacks 03LU. -/
def smallEtaleModulePullbackToposCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((smallEtaleRingedToposHom B S hS g).comp
        (smallEtaleRingedToposHom B S hS f)).toModulesHom.pullbackModules ≅
      (smallEtaleRingedToposHom B S hS (f ≫ g)).toModulesHom.pullbackModules :=
  RingedToposHom.pullbackModulesCompIso (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g) ≪≫
    Functor.isoWhiskerRight (eqToIso (congrArg (fun h => h.pullbackModules)
      (RingedToposHom.toModulesHom_eq_toRingedToposModulesHom
        (smallEtaleRingedToposHom B S hS g)))) _ ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (congrArg (fun h => h.pullbackModules)
      (RingedToposHom.toModulesHom_eq_toRingedToposModulesHom
        (smallEtaleRingedToposHom B S hS f)))) ≪≫
    modulePullbackCompIso B S hS f g ≪≫
    eqToIso (congrArg (fun h => h.pullbackModules)
      (RingedToposHom.toModulesHom_eq_toRingedToposModulesHom
        (smallEtaleRingedToposHom B S hS (f ≫ g)))).symm

/-- **Stacks 0D6D for morphisms of algebraic spaces.** `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`. -/
def smallEtaleDerivedPullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleDerivedModulePullback B S hS g ⋙ smallEtaleDerivedModulePullback B S hS f ≅
      smallEtaleDerivedModulePullback B S hS (f ≫ g) :=
  haveI : (pullbackOnHomotopy (RingedToposHom.comp (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (Z := smallEtaleRingedTopos B S hS Z)
      (smallEtaleRingedToposHom B S hS g)
      (smallEtaleRingedToposHom B S hS f))).HasLeftDerivedFunctor
      (quasiIsoTarget (Y := smallEtaleRingedTopos B S hS Z)) :=
    hasLeftDerivedFunctor_pullbackOnHomotopy (compRingedToposHom B S hS f g)
  DCAG.Cohomology.DerivedPullbackCompositionOfToposHom.derivedPullbackCompIso
      (smallEtaleRingedToposHom B S hS f) (smallEtaleRingedToposHom B S hS g) ≪≫
    derivedPullbackIsoOfIso _ _ (smallEtaleModulePullbackToposCompIso B S hS f g)

variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)

/-- The comparison `Lg^* ⋙ Lf'^* ≅ Lf^* ⋙ L(g')^*` of the two iterated derived pullbacks around a
commutative square of algebraic spaces: both are the derived pullback along the common composite
of the square. -/
def smallEtaleDerivedPullbackSquareIso :
    smallEtaleDerivedModulePullback B S hS g ⋙ smallEtaleDerivedModulePullback B S hS f' ≅
      smallEtaleDerivedModulePullback B S hS f ⋙ smallEtaleDerivedModulePullback B S hS g' :=
  smallEtaleDerivedPullbackCompIso B S hS f' g ≪≫
    eqToIso (congrArg (fun k : X' ⟶ Y => smallEtaleDerivedModulePullback B S hS k) w.symm) ≪≫
    (smallEtaleDerivedPullbackCompIso B S hS g' f).symm

end AlgebraicGeometry.Space

end
