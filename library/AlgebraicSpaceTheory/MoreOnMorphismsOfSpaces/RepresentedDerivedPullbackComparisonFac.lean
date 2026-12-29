/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/RepresentedDerivedPullbackComparisonFac.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller

/-!
# The composition isomorphism of Stacks 0D5S of a factorisation, read on complexes

The composition isomorphism `DCAG.DerivedPullback.schemeFactorIso` attached to a factorisation
`f ≫ g = k` of morphisms of schemes (Stacks 0D5S on the Zariski sites) is characterized by its
composite with the comparison of the derived pullback with degreewise pullback: on a complex `K`
it is the comparison along `g` pushed by `Lf^*`, then the comparison along `f`, then the
localization of the underived compositor of the inverse images of modules on ringed spaces
(`AlgebraicGeometry.Space.schemeFactorIso_hom_app_fac`).

## Main definitions

* `AlgebraicGeometry.Space.schemeModulePullbackHomotopy`,
  `AlgebraicGeometry.Space.schemeDerivedPullbackComparison`: degreewise inverse image on
  homotopy categories and the comparison of the derived pullback with it.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard

section Zariski

variable {X Y Z : Scheme.{u}}

/-- Degreewise inverse image of complexes of modules along the morphism of ringed spaces
underlying a morphism of schemes, on the unbounded homotopy categories. -/
abbrev schemeModulePullbackHomotopy (g : Y ⟶ Z) :=
  (RingedSpaceModuleAdjunction.modulePullback g.toLRSHom.toShHom).mapHomotopyCategory
    (ComplexShape.up ℤ)

/-- The comparison `Lg^* ⟶ g^*` of the derived pullback along the morphism of ringed spaces
underlying a morphism of schemes with degreewise pullback, with its target spelled through
`AlgebraicGeometry.Space.schemeModulePullbackHomotopy`. -/
abbrev schemeDerivedPullbackComparison (g : Y ⟶ Z) :
    DerivedCategory.Qh ⋙
        DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g.toLRSHom.toShHom ⟶
      schemeModulePullbackHomotopy g ⋙ DerivedCategory.Qh :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison g.toLRSHom.toShHom

/-- The derived pullback is a left derived functor for the comparison
`AlgebraicGeometry.Space.schemeDerivedPullbackComparison`. -/
instance isLeftDerivedFunctor_schemeDerivedPullbackComparison (g : Y ⟶ Z) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      g.toLRSHom.toShHom).IsLeftDerivedFunctor (schemeDerivedPullbackComparison g)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  inferInstanceAs ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
      g.toLRSHom.toShHom).IsLeftDerivedFunctor
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
      g.toLRSHom.toShHom) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)))

end Zariski

end AlgebraicGeometry.Space

end
