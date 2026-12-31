/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/FiniteDominant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.Categories.Subobject.CokernelOfLE
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RestrictionOnSchemes
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.CohomologyOfSheaves.Leray.Assembled
public import Preliminaries.DerivedCategories.DerivedCategory.BaseChangeBoundedBelow
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Preliminaries.MoreOnAlgebra.DerivedCategory.RightDerivedInjectiveModel
public import Preliminaries.MoreOnAlgebra.KaehlerDifferential.CartierEquality
public import Preliminaries.MoreOnAlgebra.PBasis
public import Preliminaries.SheavesOfModules.ProjectionFormula.HigherDirectImage
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.CohomologicalCriterion
public import SchemeTheory.CohomologyOfSchemes.FiniteSurjectiveAffine
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Cohomology
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Descending
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormulaInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.HighTwistDevissage.FiniteSum
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionDominant
public import SchemeTheory.MorphismsOfSchemes.Integral.Dimension
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.FunctionFieldDegree
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.Schemes.FibreResidueField
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.Varieties.Geometrically.ReducedGenericPoints
public import SchemeTheory.Varieties.NumericalIntersections.Components

/-!
# Finite dominant morphisms preserve the dimension

An integral dominant morphism of schemes is surjective, since its image is closed and dense. So the
source and the target of a finite dominant morphism have the same dimension.

## Main results

* `AlgebraicGeometry.surjective_of_isIntegralHom_of_isDominant`: an integral dominant morphism is
  surjective.
* `AlgebraicGeometry.topologicalKrullDim_eq_of_isFinite_of_isDominant`: a finite dominant morphism
  preserves the dimension.

## References

* [Stacks Project, Tag 0ECG](https://stacks.math.columbia.edu/tag/0ECG)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### An integral dominant morphism is surjective -/

/-- An integral dominant morphism of schemes is surjective. See also [EGA, IV 6.15.5]. -/
theorem surjective_of_isIntegralHom_of_isDominant {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsIntegralHom f] [IsDominant f] : Surjective f := by
  refine ⟨fun x ↦ ?_⟩
  have hx := (isDominant_iff f).mp ‹IsDominant f› x
  rwa [f.isClosedMap.isClosed_range.closure_eq] at hx

/-- The source and the target of a finite dominant morphism of schemes have the same dimension. This
is a case of [Stacks, Tag 0ECG]. See also [EGA, IV 5.4.1], [EGA, IV 5.4.2], [EGA, IV 5.6.6]. -/
theorem topologicalKrullDim_eq_of_isFinite_of_isDominant {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsFinite f] [IsDominant f] : topologicalKrullDim Y = topologicalKrullDim X :=
  have := surjective_of_isIntegralHom_of_isDominant f
  topologicalKrullDim_eq_of_isIntegralHom_of_surjective f

end AlgebraicGeometry
