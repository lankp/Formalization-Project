/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatDimensionStagePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.AlgebraicGeometry.Pullbacks
public import SchemeTheory.MoreOnFlatness.BaseChangeTransition
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.NonFlatLocusFibreDimension
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Limits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Flatness.Flattening.LimitPreserving
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.ModuleIsoFlatness
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PullbackFlatness
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Topology.NoetherianSpace
public import Preliminaries.CommutativeAlgebra.Flat.GenericFlatness
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.RingHom.FiniteType
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.Schemes.QuasiCoherent.IdealSheafComap
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.ClosedImmersion
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionLimit
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.Order.SuccPred.ENat
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MoreOnMorphisms.FlatLocus
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.Basic
public import SchemeTheory.MoreOnFlatness.Morphisms.FlatMorphisms.EtaleBase
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.FinitePresentationOpenImmersion
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import Preliminaries.Topology.Spectral.ConstructibleTopology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStackPullbackStability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionBaseChange
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationChartRestriction
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationFromAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Transport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeRestriction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FinitePresentationChartSections
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FlatModuleLocusOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatModuleInDimensionsGE
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.RelativeHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# The chart presentation of the flat-dimension condition over a test scheme

In **Situation 0CWU** — a morphism `f : X ⟶ Y` of algebraic spaces over `S` locally of finite
type and a quasi-coherent `𝒪_X`-module `F` of finite type — fix a test scheme `T` over `Y` and an
étale scheme chart `U` of the base change `X_T`.  Because `T` is a scheme, the algebraic space it
represents has the *identity* chart, so `U` and that identity chart form a commuting square of
étale scheme charts of `f_T : X_T ⟶ T`, and the chart morphism `U ⟶ T` together with the
restriction of `F_T` to `U` is a situation of **Stacks 05MT**.

This file builds that situation and shows that the condition of **Stacks 0CWT** on a test scheme
`T'` over `T` is exactly the condition of Stacks 05MT for it at `T'`, viewed as a scheme over the
scheme underlying `T`.  That is the chart presentation of the proof of **Stacks 0CWW**, clause
(2), read over a test scheme instead of over `Y`: no base change of a chart of `Y` is involved,
and the value of the presentation at `T'` is `T'` itself.

## Main results

* **The presentation**, in the namespace
  `AlgebraicGeometry.Space.FlatDimensionSituation`:
  `isFlatInDimensionsGEAfterBaseChange_iff_stageSituation`.  For a morphism `T' ⟶ T` of test
  schemes and a *surjective* chart `U` of `X_T`, the base change `F_{T'}` is flat over `T'` in
  dimensions `≥ n` exactly when the base change of the situation of Stacks 05MT to `T'` is.

## Implementation notes

The identity chart of a represented algebraic space is
`AlgebraicGeometry.Space.idEtaleChart`; its structure morphism is an identity, so it is
surjective and the commutation of the square of `identityTargetChartDiagram` is the defining
equation of `CategoryTheory.Functor.preimage` of the composite `U ⟶ X_T ⟶ T`.

The affine chart of `X_T` is obtained from quasi-compactness of `f` in the sense of
**Stacks 03HE**, which is a statement about base changes along morphisms *from quasi-compact
algebraic spaces*, applied at the algebraic space represented by the affine scheme `T`; the chart
is then **Stacks 03H6**,
`AlgebraicGeometry.Space.isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover`.  The
étale half of what that produces is étaleness of a morphism of algebraic spaces in the sense of
Stacks 03FR, and `AlgebraicGeometry.Space.isEtaleChart_of_isEtale` reads it as the chart
property, by testing the definition at the identity of the source.

The cartesian square of schemes is obtained by pasting the representability square of the
transition morphism `X_{T'} ⟶ X_T` with the cartesian square of the two base changes, exactly as
`StacksFrontier/AlgebraicGeometry/Spaces/ChartBaseChangeAffineTest.lean` does for a base change by a
test object: all four corners of the pasted square of presheaves are representable, so it
descends to the big fppf category by full faithfulness of the Yoneda embedding and from there to
schemes.

Transporting the condition of Stacks 0CWG across that square, in both directions, is
`AlgebraicGeometry.flatInDimensions_canonical_of_isPullback` and
`AlgebraicGeometry.flatInDimensions_of_isPullback_canonical` of
`StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctor/FlatDimensionLimitPreserving.lean`,
which compare an arbitrary cartesian square with the chosen fibre product.

The module comparison is `AlgebraicGeometry.Space.restrictToChartBaseChangeIso`, the
compatibility of the chart restriction of Stacks 03M0 with the inverse image of Stacks 03LW,
followed by the composition comparison of Stacks 03LU identifying the inverse image of `F_T`
along the transition morphism with `F_{T'}`.  The square of charts it is applied to is not
cartesian as a square of charts, and does not need to be.

Quasi-compactness of the presenting chart morphism is read off affineness of both of its ends:
both are affine schemes, so the morphism is affine and therefore quasi-compact.

## References

* [Stacks Project, Tag 0CWW](https://stacks.math.columbia.edu/tag/0CWW)
* [Stacks Project, Tag 0CWU](https://stacks.math.columbia.edu/tag/0CWU)
* [Stacks Project, Tag 0CWS](https://stacks.math.columbia.edu/tag/0CWS)
* [Stacks Project, Tag 0CWT](https://stacks.math.columbia.edu/tag/0CWT)
* [Stacks Project, Tag 0CWG](https://stacks.math.columbia.edu/tag/0CWG)
* [Stacks Project, Tag 05MT](https://stacks.math.columbia.edu/tag/05MT)
* [Stacks Project, Tag 05MV](https://stacks.math.columbia.edu/tag/05MV)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03H6](https://stacks.math.columbia.edu/tag/03H6)
* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03FR](https://stacks.math.columbia.edu/tag/03FR)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 03XR](https://stacks.math.columbia.edu/tag/03XR)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Pullbacks of presheaves on the big fppf site over `S`, given directly: instance search for
them times out under Lean v4.35.0. -/
local instance (priority := high) hasPullbacks_presheaf_FlatDimensionStagePresentation :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  CategoryTheory.Limits.functorCategoryHasLimitsOfShape

/-- The pullback of two morphisms of presheaves on the big fppf site over `S`. -/
local instance (priority := high) hasPullback_presheaf_FlatDimensionStagePresentation
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### Étale charts out of étale morphisms -/

/-- A morphism from a representable presheaf which is étale in the sense of **Stacks 03FR** is
an étale chart: test the defining condition at the identity of the source. -/
theorem isEtaleChart_of_isEtale {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {W : BigFppfOver B S hS} (p : yoneda.obj W ⟶ F) (hp : IsEtale B S hS p) :
    IsEtaleChart B S hS F (CostructuredArrow.mk p) := by
  have h := hp W (𝟙 (yoneda.obj W)) (presheaf_etale_id B S hS W)
  rwa [Category.id_comp] at h

end AlgebraicGeometry.Space

end
