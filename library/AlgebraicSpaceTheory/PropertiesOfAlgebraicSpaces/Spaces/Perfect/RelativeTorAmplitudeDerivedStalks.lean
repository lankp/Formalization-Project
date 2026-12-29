/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RelativeTorAmplitudeDerivedStalks.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.Relative
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedDerivedPullbackQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkStructureMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkPullbackEtaleLocalRing
public import Preliminaries.ModulesOnSites.Sheaf.StalkBaseChangeMate
public import Preliminaries.SitesAndSheaves.Point.ModuleStalkDerived

/-!
# Derived stalks of relative objects on the small étale site of an algebraic space

This file computes two derived stalks at a geometric point, as they occur in Stacks 0DL2.

* For a morphism `f : X ⟶ Y` of algebraic spaces and an object `E` of `D(𝒪_X)` represented by a
  complex `K`, the derived stalk at `x̄` of `E` read in `D(f⁻¹𝒪_Y)` is the stalk complex `K_x̄`
  with scalars restricted along the fibre `(f⁻¹𝒪_Y)_x̄ ⟶ 𝒪_{X,x̄}` of the structure map.
* For a *flat* morphism `g : X' ⟶ X`, the derived pullback `Lg^*` of Stacks 06YY is computed
  degreewise, and the stalk of the degreewise pullback at a geometric point `x̄'` of `X'` is the
  extension of scalars of the stalk at `g(x̄')` (Stacks 05V5).

## Main definitions

* `AlgebraicGeometry.Space.scalarRestrictionStalkIso`: the stalk of restriction of scalars along
  `f⁻¹𝒪_Y ⟶ 𝒪_X` is restriction of scalars of the stalk.

## Implementation notes

Two spellings of the categories of `𝒪`-modules occur: `AlgebraicGeometry.Space.Modules`, over the
small étale ringed site, and modules over the structure sheaf of the small étale ringed topos,
over which the derived pullback is stated. The restriction-of-scalars side is stated in the first
and the pullback side in the second. The instance
`DCAG.Cohomology.SiteModules.moduleSheavesAbelian` is switched off where the derived category of
modules over the ringed topos is formed, and the derived categories use the model
`HasDerivedCategory.standard`.

## References

* [Stacks Project, Tag 0DL2](https://stacks.math.columbia.edu/tag/0DL2)
* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
* [Stacks Project, Tag 04EQ](https://stacks.math.columbia.edu/tag/04EQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section ScalarRestriction

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (x : GeometricPoint B S hS X.1)

/-- The stalk of restriction of scalars along `f⁻¹𝒪_Y ⟶ 𝒪_X` at a geometric point `x̄` of
`X` is restriction of scalars of the stalk along the fibre `(f⁻¹𝒪_Y)_x̄ ⟶ 𝒪_{X,x̄}` of the
structure map, naturally in the `𝒪_X`-module. -/
def scalarRestrictionStalkIso :
    scalarRestriction B S hS f ⋙
        DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
          (inverseImageRingedSite B S hS f).O ≅
      DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
          (smallEtaleRingedTopos B S hS X).O ⋙
        ModuleCat.restrictScalars (DCAG.SitePointBaseChange.stalkRingHom
          (smallEtaleRingedToposHom B S hS f).fSharpInverseImage.hom
          (etaleSitePoint B S hS X.1 x X.2)) :=
  DCAG.Sheaves.StalkPullback.restrictScalarsSheafStalkNatIso (etaleSitePoint B S hS X.1 x X.2)
    (smallEtaleRingedToposHom B S hS f).fSharpInverseImage.hom
    (DCAG.SheafOfModules.Tensor.ringSheaf (inverseImageRingedSite B S hS f).O).property
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).property

end ScalarRestriction

section Pullback

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

end Pullback

end AlgebraicGeometry.Space

end
