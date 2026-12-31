/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpaceRationalFunctionChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Different.Support.EtaleDiscreteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicAffineOpenSeparated
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicQuasicoherent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafImageQuasicoherent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ChartBasicOpenLocalization
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.NoetherianApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Normalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseOpenChartSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleSchematicLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalkAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import Preliminaries.Categories.SubfunctorFactor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEssentialImage
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SheavesOfModules.MeromorphicGenericPointDecomposition.Coproduct
public import SchemeTheory.ConstructionsOfSchemes.FiniteTypeSubalgebra.Coproducts
public import SchemeTheory.ConstructionsOfSchemes.MeromorphicGenericPointDecomposition.Quasicoherent
public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.GenericPointSheaf.Sections
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange

/-!
# Open subsets of open immersion charts

An étale chart that is an open immersion stays one when it is restricted to an open subset.

## References

* [Stacks Project, Tag 0ENA](https://stacks.math.columbia.edu/tag/0ENA)
* [Stacks Project, Tag 0EMP](https://stacks.math.columbia.edu/tag/0EMP)
* [Stacks Project, Tag 0EMM](https://stacks.math.columbia.edu/tag/0EMM)
* [Stacks Project, Tag 0EN3](https://stacks.math.columbia.edu/tag/0EN3)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The inclusion of an open subscheme is an open immersion of algebraic spaces. -/
theorem isOpenImmersion_yoneda_map_openSubHom (A : BigFppfOver B S hS)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    IsOpenImmersion B S hS (yoneda.map (openSubHom A O)) := by
  refine presheaf_yoneda_map_of_inverseImage B S hS inferInstance (openSubHom A O) ?_
  rw [toScheme_map_openSubHom]
  exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion O.ι)

/-- Let `C` be an étale chart that is an open immersion. Its restriction to an open subset is an
open immersion. -/
theorem isOpenImmersion_openChart {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (C : SmallEtale B S hS F) (hC : IsOpenImmersion B S hS C.1.hom)
    (O : (chartScheme C).Opens) :
    IsOpenImmersion B S hS (openChart B S hS F C O).1.hom := by
  change IsOpenImmersion B S hS (yoneda.map (openSubHom C.obj.left O) ≫ C.1.hom)
  exact isOpenImmersion_comp B S hS _ _ (isOpenImmersion_yoneda_map_openSubHom _ O) hC

end AlgebraicGeometry.Space

end
