/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/RelativeDescentHomDescentModel.lean,
RelativeDescentHomDescentZariski.lean,
RepresentedDerivedPullbackComparisonFac.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists

/-!
# Derived pullback of schemes and of the algebraic spaces they represent

## Main definitions

* `zariskiEtaleDerived`: the functor `D(𝒪_T) ⥤ D(𝒪_{h_T})` from the derived category of modules on
  the Zariski site of a scheme `T` to that of modules on the small étale site.
* `schemeDerivedPullbackComparison`: the comparison map `Lg^* ⟶ g^*` for a morphism `g` of schemes.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 071Q
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

/-- The category of modules on the small étale site of an algebraic space is preadditive. This is
Mathlib's instance with its universes given, for use as a local instance. -/
abbrev preadditiveSmallEtaleModules {B : BigFppfSite.{u}}
    {S : Scheme.{u}} {hS : B.Contains S} (X : AlgebraicSpaces B S hS) :
    Preadditive (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  SheafOfModules.instPreadditive _

attribute [local instance 6000] preadditiveSmallEtaleModules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The pullback along the morphism of algebraic spaces given by a morphism of the site has a left
derived functor. -/
instance hasLeftDerivedFunctor_representedSpaceMap {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    (smallEtaleModulePullbackOnHomotopy B S hS (representedSpaceMap B S hS g)).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩) :=
  hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS _

attribute [local instance]
  _root_.AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule

/-- For an object `T` of the big fppf site, the functor `D(𝒪_T) ⥤ D(𝒪_{h_T})` induced by the exact
functor from modules on the scheme `T` to modules on the small étale site. -/
def zariskiEtaleDerived (T : BigFppfOver B S hS) :
    DerivedCategory (SheafOfModules.{u}
      (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
        ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩)) :=
  (representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T)).mapDerivedCategory

section

variable {X Y Z : Scheme.{u}}

/-- The pullback of complexes of modules along a morphism of schemes, on homotopy categories. -/
abbrev schemeModulePullbackHomotopy (g : Y ⟶ Z) :=
  (RingedSpaceModuleAdjunction.modulePullback g.toLRSHom.toShHom).mapHomotopyCategory
    (ComplexShape.up ℤ)

/-- The comparison map `Lg^* ⟶ g^*` for a morphism `g` of schemes. -/
abbrev schemeDerivedPullbackComparison (g : Y ⟶ Z) :
    DerivedCategory.Qh ⋙
        DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g.toLRSHom.toShHom ⟶
      schemeModulePullbackHomotopy g ⋙ DerivedCategory.Qh :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison g.toLRSHom.toShHom

/-- The functor `Lg^*` with the comparison map is the left derived functor of `g^*`. -/
instance isLeftDerivedFunctor_schemeDerivedPullbackComparison (g : Y ⟶ Z) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      g.toLRSHom.toShHom).IsLeftDerivedFunctor (schemeDerivedPullbackComparison g)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  inferInstanceAs ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      g.toLRSHom.toShHom).IsLeftDerivedFunctor
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
      g.toLRSHom.toShHom) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))

end

end AlgebraicGeometry.Space
