/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SurfaceTransfer/DominatingNormalizationReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalNormalization
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Defs
public import Preliminaries.CommutativeAlgebra.Flat.ReducedFibres
public import Preliminaries.CommutativeAlgebra.Nagata.CompleteLocalRing
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.IntegralClosure
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import Preliminaries.Topology.Noetherian.QuasiCompactLocally
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.EtaleAtPoint
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationAtlasChart
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.NormalizationAtlasQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.NormalizationAtlasRelation
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Fibre
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.MorphismsOfSchemes.Normalization.FlatCodimensionZero
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.MorphismsOfSchemes.Normalization.Size
public import Preliminaries.SetTheory.OpenCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationChartObject
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChowTwistWitness
public import SchemeTheory.MorphismsOfSchemes.Integral.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DimensionEtaleInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FiniteProperQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ConstructibleSets
public import SchemeTheory.PropertiesOfSchemes.Normal
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.SchematicLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BirationalMorphism.ChartFactorization
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.BirationalMorphism.IsBirational
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Normalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Normal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationCancellation

/-!
# Reducing a proper birational morphism over a Nagata space to normal spaces

Let `X` be a Noetherian Nagata algebraic space over a scheme `S` and let `f : Y ⟶ X` be a proper
birational morphism. The first paragraph of the proof of Stacks 0BHM replaces `Y` by its
normalization `Y^ν` and `X` by its normalization `X₀ = X^ν`: the morphism `Y^ν ⟶ X` factors
through `X^ν` (Stacks 0BBG), and the factoring morphism `Y^ν ⟶ X^ν` is again proper and
birational. This file records that step together with the properties of `X^ν` that the rest of
the proof consumes: `X^ν ⟶ X` is finite, hence proper (Stacks 0BB5, 04NZ), and `X^ν` is normal,
Noetherian, Nagata and of dimension at most that of `X`, while `Y^ν` is normal, hence reduced.

## Main results

* `AlgebraicGeometry.Space.isNoetherian_of_isProper`: an algebraic space proper over a
  Noetherian algebraic space is Noetherian.

## References

* [Stacks Project, Tag 0BHM](https://stacks.math.columbia.edu/tag/0BHM)
* [Stacks Project, Tag 0BBG](https://stacks.math.columbia.edu/tag/0BBG)
* [Stacks Project, Tag 0BB5](https://stacks.math.columbia.edu/tag/0BB5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **An algebraic space proper over a Noetherian algebraic space is Noetherian**: it is
quasi-compact because the morphism and the target are, absolutely quasi-separated because the
morphism is separated and the target is quasi-separated, and locally Noetherian because the
morphism is locally of finite type (Stacks 04ZK). -/
theorem isNoetherian_of_isProper (hZ : B.Contains (⊤_ Scheme.{u}))
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hYN : IsNoetherian B S hS hZ Y) (f : X ⟶ Y)
    (hf : IsProper B S hS f) : IsNoetherian B S hS hZ X :=
  ⟨isQuasiCompactSpace_source_of_isQuasiCompact B S hS hY hYN.1 hf.2.1.2,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hZ hX hYN.2.1
      (isQuasiSeparated_of_isSeparated B S hS hf.1),
    isLocallyNoetherian_of_isLocallyOfFiniteType B S hS hX hY f hf.2.1.1 hYN.2.2⟩

end AlgebraicGeometry.Space

end
