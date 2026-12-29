/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestrictionCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import Preliminaries.SetTheory.Affine
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPointEtaleLift
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Quot.CurvesPlusStrictlyFull
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportChartZariski
public import Mathlib.Data.List.TFAE
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.FilteredColimits
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselizationColimit
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RingHom.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import Mathlib
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Projective
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.UniversallyExact
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatFibre
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeRestriction
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.IdealSheafDataFromCartesian

/-!
# The chart restriction of a quasi-coherent module is the chart-scheme transport

Let `X` be an algebraic space over a scheme `S` in a big fppf site `B`, let `M` be a
quasi-coherent `𝒪_X`-module and let `A` be an étale scheme chart of `X`.  Two constructions
carry `M` to a module on the Zariski site of the chart's scheme:
`AlgebraicGeometry.Space.restrictToChart` restricts the sections along
`AlgebraicGeometry.Space.openChartFunctor` and sheafifies, while
`AlgebraicGeometry.Space.chartSchemeModule` goes through the comparison equivalences of
Stacks 04M0 and of Descent, Proposition 03DX (2).  This file identifies the two.

## Main definitions

* `AlgebraicGeometry.Space.openChartFunctorIsoChartComparisonFunctor`: the identification of the
  index functor of the chart restriction with the composite comparison functor of the chart.
* `AlgebraicGeometry.Space.restrictToChartSchemeIsoChartComparisonPushforward`,
  `AlgebraicGeometry.Space.restrictToChartSchemeIsoChartSchemeModule` and
  `AlgebraicGeometry.Space.restrictToChartIsoChartSchemeModule`: the two readings of the chart
  restriction are isomorphic to the chart-scheme transport.

## Main results

* `AlgebraicGeometry.Space.chartComparisonRingMap_comp_sheafPushforwardContinuousNatTrans`: the
  two structure maps are compatible with that identification.

## Implementation notes

The equality of the two index functors is used through `CategoryTheory.NatIso.ofComponents`
rather than through `CategoryTheory.eqToIso`, because `SheafOfModules.pushforwardCongr₂` asks for
the component of the comparison at each Zariski open, and the component of
`CategoryTheory.eqToIso` at an equality of functors is not that component on the nose.

Each step is stated as its own declaration: assembled into a single proof they exhaust the
heartbeat budget.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 056L](https://stacks.math.columbia.edu/tag/056L)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### The two index functors -/

/-- The index functor of the chart restriction and the composite comparison functor of the chart
agree on each Zariski open of the chart's scheme. -/
theorem openChartFunctor_obj_eq_chartComparisonFunctor_obj (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens) :
    (openChartFunctor B S hS X.1 A).obj V = (chartComparisonFunctor B S hS X A).obj V :=
  (openChart_eq_chartLocalization_opensObj B S hS X A V).symm

/-- The identification of the two index functors, as an isomorphism of functors. -/
noncomputable def openChartFunctorIsoChartComparisonFunctor (A : SmallEtale B S hS X.1) :
    openChartFunctor B S hS X.1 A ≅ chartComparisonFunctor B S hS X A :=
  NatIso.ofComponents
    (fun V => eqToIso (openChartFunctor_obj_eq_chartComparisonFunctor_obj B S hS X A V))
    (fun _ => by
      apply hom_ext_of_toScheme_map_eq
      rw [eqToIso.hom, eqToIso.hom, Functor.map_comp, Functor.map_comp, Functor.map_comp,
        Functor.map_comp, eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map]
      rfl)

/-- **The index functor of the chart restriction is continuous** from the small Zariski site of
the chart's scheme to the small étale site of `X`. -/
instance isContinuous_openChartFunctor (A : SmallEtale B S hS X.1) :
    (openChartFunctor B S hS X.1 A).IsContinuous
      (Opens.grothendieckTopology ↥(chartScheme A)) (SmallEtale.topology B S hS X.1) :=
  Functor.isContinuous_of_iso
    (openChartFunctorIsoChartComparisonFunctor B S hS X A).symm _ _

/-! ### The two structure maps -/

/-- The counit of the comparison of the two small étale sites is the identity at the étale chart
which a Zariski open of the chart's scheme cuts out. -/
theorem counit_representedSmallEtaleEquivalence_opensObj (A : SmallEtale B S hS X.1)
    (O : (chartScheme A).Opens) :
    (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A)).counit.app
        (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
          (chartScheme A) (chartFppfObject B S hS X A).left.property O) = 𝟙 _ :=
  @Subsingleton.elim _ (_root_.AlgebraicGeometry.SmallEtale.subsingleton_hom_opensToSmallEtale
    (associatedBigEtaleSite B) (chartScheme A)
    (chartFppfObject B S hS X A).left.property _ O) _ _

/-- The structure map of the comparison of the two small étale sites is the identity at the
étale chart which a Zariski open of the chart's scheme cuts out. -/
theorem reindexBackSharp_hom_app_opensObj (A : SmallEtale B S hS X.1)
    (O : (chartScheme A).Opens) :
    (DCAG.SheafOfModules.reindexBackSharp
        (J' := SmallEtale.topology B S hS (yoneda.obj (chartFppfObject B S hS X A)))
        (representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A))
        (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A))).hom.app
      (op (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property O)) = 𝟙 _ := by
  change (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)).obj.map
    ((representedSmallEtaleEquivalence B S hS (chartFppfObject B S hS X A)).counit.app
      (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
        (chartScheme A) (chartFppfObject B S hS X A).left.property O)).op = 𝟙 _
  exact (congrArg (fun k =>
      (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)).obj.map
        (Quiver.Hom.op k)) (counit_representedSmallEtaleEquivalence_opensObj B S hS X A O)).trans
    ((congrArg (representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)).obj.map
      op_id).trans
      ((representedSchemeStructureSheaf B S hS (chartFppfObject B S hS X A)).obj.map_id _))

/-- The map of structure sheaves induced by the comparison of the two index functors is the
identity at each Zariski open of the chart's scheme. -/
theorem sheafPushforwardContinuousNatTrans_openChartFunctorIso_app
    (A : SmallEtale B S hS X.1) (O : (Opens ↥(chartScheme A))ᵒᵖ) :
    ((Functor.sheafPushforwardContinuousNatTrans
        (openChartFunctorIsoChartComparisonFunctor B S hS X A).hom
        RingCat.{u} (Opens.grothendieckTopology ↥(chartScheme A))
        (SmallEtale.topology B S hS X.1)).app
      (structureRingSheaf B S hS X)).hom.app O = 𝟙 _ := by
  change (structureRingSheaf B S hS X).obj.map
    (eqToHom (openChartFunctor_obj_eq_chartComparisonFunctor_obj B S hS X A O.unop)).op = 𝟙 _
  exact (congrArg (structureRingSheaf B S hS X).obj.map (eqToHom_op _)).trans
    ((eqToHom_map (structureRingSheaf B S hS X).obj _).trans rfl)

/-- **The composite structure map of a chart and the structure map of the chart restriction are
compatible with the comparison of the two index functors.** -/
theorem chartComparisonRingMap_comp_sheafPushforwardContinuousNatTrans
    (A : SmallEtale B S hS X.1) :
    chartComparisonRingMap B S hS X A ≫
        (Functor.sheafPushforwardContinuousNatTrans
          (openChartFunctorIsoChartComparisonFunctor B S hS X A).hom
          RingCat.{u} (Opens.grothendieckTopology ↥(chartScheme A))
          (SmallEtale.topology B S hS X.1)).app (structureRingSheaf B S hS X) =
      chartSchemeRestrictionSheafHom B S hS X.2 A := by
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun O => ?_)
  change (chartComparisonRingMap B S hS X A).hom.app O ≫
      ((Functor.sheafPushforwardContinuousNatTrans
        (openChartFunctorIsoChartComparisonFunctor B S hS X A).hom
        RingCat.{u} (Opens.grothendieckTopology ↥(chartScheme A))
        (SmallEtale.topology B S hS X.1)).app
      (structureRingSheaf B S hS X)).hom.app O =
    (chartSchemeRestrictionSheafHom B S hS X.2 A).hom.app O
  refine (congrArg (fun k => (chartComparisonRingMap B S hS X A).hom.app O ≫ k)
      (sheafPushforwardContinuousNatTrans_openChartFunctorIso_app B S hS X A O)).trans ?_
  refine (Category.comp_id ((chartComparisonRingMap B S hS X A).hom.app O)).trans ?_
  refine RingCat.hom_ext ?_
  rw [chartComparisonRingMap_hom_app]
  change RingHom.comp _ _ = _
  rw [reindexBackSharp_hom_app_opensObj]
  rfl

/-! ### The chart restriction is the chart-scheme transport -/

/-- **The restriction of an `𝒪_X`-module to the scheme of an étale chart is the direct image of
the module along the composite comparison functor of the chart.** -/
noncomputable def restrictToChartSchemeIsoChartComparisonPushforward
    (A : SmallEtale B S hS X.1) (N : Modules.{u, u} B S hS X.1 X.2) :
    restrictToChartScheme B S hS X.1 X.2 N A ≅
      (SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).obj N :=
  restrictToChartSchemeIsoPushforward B S hS X.2 A N ≪≫
    ((SheafOfModules.pushforwardCongr₂ (chartComparisonRingMap B S hS X A)
      (ψ := chartSchemeRestrictionSheafHom B S hS X.2 A)
      (openChartFunctorIsoChartComparisonFunctor B S hS X A)
      (chartComparisonRingMap_comp_sheafPushforwardContinuousNatTrans B S hS X A)).app N).symm

/-- **The Zariski reading of the chart restriction of a quasi-coherent `𝒪_X`-module is the
chart-scheme transport.** -/
noncomputable def restrictToChartSchemeIsoChartSchemeModule
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    restrictToChartScheme B S hS X.1 X.2 M A ≅ chartSchemeModule B S hS X M hM A :=
  restrictToChartSchemeIsoChartComparisonPushforward B S hS X A M ≪≫
    eqToIso (restrictModule_chartSchemeEtaleModule_eq_pushforward B S hS X M hM A).symm ≪≫
      (chartSchemeModuleIsoRestrictModule B S hS X M hM A).symm

/-- **The chart restriction of a quasi-coherent `𝒪_X`-module is the chart-scheme transport.** -/
noncomputable def restrictToChartIsoChartSchemeModule
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    restrictToChart B S hS X.2 M A ≅ chartSchemeModule B S hS X M hM A :=
  restrictToChartIsoRestrictToChartScheme B S hS X.2 M A ≪≫
    restrictToChartSchemeIsoChartSchemeModule B S hS X M hM A

end AlgebraicGeometry.Space

end
