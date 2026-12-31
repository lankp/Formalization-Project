/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ProperClosedSubspaceStage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseEquivalence
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GenericRationalFunctions
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.IntegralClosedImage
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ProperPullbackSquare
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Induction
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSchemeTheoreticSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubmoduleColimitNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleFlatBaseChangeQuasicoherent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DominantGenericPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreFiniteDecent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ClosedSubspaceApproximation
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ModulesOnSpaces
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Perfect.ProperModuleSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Presentation.Points
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import Preliminaries.Categories.SubfunctorFactor
public import Preliminaries.CommutativeAlgebra.Localization.LocalizedModuleTwoStep
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.LimitsOfSchemes.EventualFiniteness.Basic
public import SchemeTheory.MoreOnMorphisms.Topologies.Etale.FiniteFreeDominationAffine

/-!
# Cartesian squares of algebraic spaces

A cartesian square of presheaves whose vertices are algebraic spaces is cartesian in the category of
algebraic spaces. In such a square the base change of a morphism of finite type is of finite type.

## Main results

* `AlgebraicGeometry.Space.isPullback_algebraicSpaces_homMk`: a cartesian square of presheaves whose
  four vertices are algebraic spaces is cartesian in the category of algebraic spaces.
* `AlgebraicGeometry.Space.isFiniteType_of_isPullback_of_isAlgebraicSpace`: in a cartesian square of
  presheaves whose vertices are algebraic spaces, the base change of a morphism of finite type is of
  finite type ([Stacks Project, Tag 03XH]).

## References

* [Stacks Project, Tag 03XH](https://stacks.math.columbia.edu/tag/03XH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Transport of properties along cartesian squares of presheaves -/

/-- A cartesian square of presheaves whose four vertices are algebraic spaces is cartesian in the
category of algebraic spaces. -/
theorem isPullback_algebraicSpaces_homMk
    {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hY' : IsAlgebraicSpace B S hS Y') (hY : IsAlgebraicSpace B S hS Y)
    (sq : IsPullback g' f' f g) :
    IsPullback (ObjectProperty.homMk g' : (⟨X', hX'⟩ : AlgebraicSpaces B S hS) ⟶ ⟨X, hX⟩)
      (ObjectProperty.homMk f' : (⟨X', hX'⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y', hY'⟩)
      (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
      (ObjectProperty.homMk g : (⟨Y', hY'⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩) :=
  IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ sq.w) sq

/-- In a cartesian square of presheaves whose vertices are algebraic spaces, the base change of a
morphism of finite type is of finite type ([Stacks Project, Tag 03XH]). -/
theorem isFiniteType_of_isPullback_of_isAlgebraicSpace
    {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hY' : IsAlgebraicSpace B S hS Y') (hY : IsAlgebraicSpace B S hS Y)
    (sq : IsPullback g' f' f g) (hf : IsFiniteType B S hS f) :
    IsFiniteType B S hS f' :=
  (isFiniteType_isStableUnderBaseChange B S hS).of_isPullback
    (isPullback_algebraicSpaces_homMk B S hS hX' hX hY' hY sq) hf

end AlgebraicGeometry.Space

end
