/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedPullbackAlongIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackComposition
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModulePullbackSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ChartLocalPerfectness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# The derived pullback of modules along an isomorphism of algebraic spaces

Let `B` be a big fppf site, `S` a scheme contained in it, and let `X`, `Y` be algebraic spaces over
`S`. The derived pullback `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` along a morphism `f : X ⟶ Y` is
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullback`, Tag 06YY for the morphism of small étale
ringed topoi of Stacks 03G8.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackHomInvIso` and
  `smallEtaleDerivedModulePullbackInvHomIso`: for `e : X ≅ Y`, the two round trips
  `L(e.inv)^* ⋙ L(e.hom)^* ≅ 𝟭 D(𝒪_X)` and `L(e.hom)^* ⋙ L(e.inv)^* ≅ 𝟭 D(𝒪_Y)`.
* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackEquivalence`: `Le^*` as an equivalence
  `D(𝒪_Y) ≌ D(𝒪_X)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- The derived pullback along an isomorphism, composed with the derived pullback along its inverse,
is isomorphic to the identity functor of `D(𝒪_X)`. -/
def smallEtaleDerivedModulePullbackHomInvIso (e : X ≅ Y) :
    smallEtaleDerivedModulePullback B S hS e.inv ⋙ smallEtaleDerivedModulePullback B S hS e.hom ≅
      𝟭 (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :=
  smallEtaleDerivedModulePullbackCompIso B S hS e.hom e.inv ≪≫
    smallEtaleDerivedModulePullbackCongr B S hS e.hom_inv_id ≪≫
      smallEtaleDerivedModulePullbackIdIso B S hS X

/-- **The derived pullback along the inverse of an isomorphism, composed with the derived pullback
along the isomorphism**, is the identity functor of `D(𝒪_Y)`: Stacks 0D6D for `e.inv ≫ e.hom = 𝟙 Y`,
followed by the unit law `L(𝟙 Y)^* ≅ 𝟭`. -/
def smallEtaleDerivedModulePullbackInvHomIso (e : X ≅ Y) :
    smallEtaleDerivedModulePullback B S hS e.hom ⋙ smallEtaleDerivedModulePullback B S hS e.inv ≅
      𝟭 (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) :=
  smallEtaleDerivedModulePullbackCompIso B S hS e.inv e.hom ≪≫
    smallEtaleDerivedModulePullbackCongr B S hS e.inv_hom_id ≪≫
      smallEtaleDerivedModulePullbackIdIso B S hS Y

/-- **The derived pullback along an isomorphism of algebraic spaces is an equivalence of derived
categories** `D(𝒪_Y) ≌ D(𝒪_X)`, with the derived pullback along the inverse isomorphism as its
inverse. -/
def smallEtaleDerivedModulePullbackEquivalence (e : X ≅ Y) :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ≌
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  CategoryTheory.Equivalence.mk (smallEtaleDerivedModulePullback B S hS e.hom)
    (smallEtaleDerivedModulePullback B S hS e.inv)
    (smallEtaleDerivedModulePullbackInvHomIso B S hS e).symm
    (smallEtaleDerivedModulePullbackHomInvIso B S hS e)

/-- The functor of `smallEtaleDerivedModulePullbackEquivalence B S hS e` is the derived pullback
along `e.hom`. -/
@[simp]
theorem smallEtaleDerivedModulePullbackEquivalence_functor (e : X ≅ Y) :
    (smallEtaleDerivedModulePullbackEquivalence B S hS e).functor =
      smallEtaleDerivedModulePullback B S hS e.hom :=
  rfl

/-- The inverse of `smallEtaleDerivedModulePullbackEquivalence B S hS e` is the derived pullback
along `e.inv`. -/
@[simp]
theorem smallEtaleDerivedModulePullbackEquivalence_inverse (e : X ≅ Y) :
    (smallEtaleDerivedModulePullbackEquivalence B S hS e).inverse =
      smallEtaleDerivedModulePullback B S hS e.inv :=
  rfl

end AlgebraicGeometry.Space
