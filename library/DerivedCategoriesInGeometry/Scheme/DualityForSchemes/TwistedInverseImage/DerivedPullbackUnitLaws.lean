/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/DerivedPullbackUnitLaws.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.DerivedPullbackUnitLawsOfRingedSpace
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersion
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange

/-!
# Derived pullback along the identity of a scheme

For morphisms of schemes, the isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` of [Stacks, Tag 0D5S] is the
whiskered isomorphism `L(𝟙)^* ≅ 𝟭` if `f` or `g` is an identity.

## Main results

* `DCAG.Duality.derivedPullbackCompIso_id_comp`, `DCAG.Duality.derivedPullbackCompIso_comp_id`: the
  unit laws.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

-- `D(R)` for a sheaf of rings and `D(𝒪_X)` in the locally small models, which are not global
-- instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor
open DCAG.DerivedPullback.Composition (derivedPullbackIdIsoOfRingedSpace
  derivedPullbackCompIsoCanonical_id_comp_anyModel
  derivedPullbackCompIsoCanonical_comp_id_anyModel)

universe u

namespace DCAG.Duality

/-- **The left unit law for the composition of derived pullbacks of schemes**: the isomorphism
`Lg^* ⋙ L(𝟙 Y)^* ≅ L(𝟙 Y ≫ g)^*` is the whiskered isomorphism `L(𝟙 Y)^* ≅ 𝟭`. -/
theorem derivedPullbackCompIso_id_comp (Y : Scheme.{u}) {Z : Scheme.{u}} (g : Y ⟶ Z) :
    derivedPullbackCompIso (𝟙 Y) g =
      isoWhiskerLeft (derivedPullback g) (derivedPullbackIdIso Y) ≪≫
        rightUnitor (derivedPullback g) :=
  derivedPullbackCompIsoCanonical_id_comp_anyModel (Scheme.Hom.toLRSHom g).toShHom

/-- **The right unit law for the composition of derived pullbacks of schemes**: the isomorphism
`L(𝟙 Y)^* ⋙ Lf^* ≅ L(f ≫ 𝟙 Y)^*` is the whiskered isomorphism `L(𝟙 Y)^* ≅ 𝟭`. -/
theorem derivedPullbackCompIso_comp_id {X Y : Scheme.{u}} (f : X ⟶ Y) :
    derivedPullbackCompIso f (𝟙 Y) =
      isoWhiskerRight (derivedPullbackIdIso Y) (derivedPullback f) ≪≫
        leftUnitor (derivedPullback f) :=
  derivedPullbackCompIsoCanonical_comp_id_anyModel (Scheme.Hom.toLRSHom f).toShHom

end DCAG.Duality

end
