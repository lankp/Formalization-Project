/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/RelativeConditionComparisons.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableImpliesFiniteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Degree
public import SchemeTheory.PropertiesOfSchemes.Serre
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# Reasonable morphisms of algebraic spaces are decent

## Main results

* `AlgebraicGeometry.Space.isDecent_of_isReasonable`: the statement above (Stacks 03M5).

## References

* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 03L4](https://stacks.math.columbia.edu/tag/03L4)
* [Stacks Project, Tag 03M5](https://stacks.math.columbia.edu/tag/03M5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03M5**.  A reasonable morphism of algebraic spaces is decent. -/
@[stacks 03M5 "reasonable implies decent"]
theorem isDecent_of_isReasonable (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsReasonable B S hS f) :
    IsDecent B S hS f := by
  intro T g
  have halg := isAlgebraicSpace_pullback B S hS g f (isAlgebraicSpace_yoneda B S hS T) hX hY
  exact (isDecentSpace_iff_hasFiniteChartAndRelationFibersAtEveryPoint B S hS _ halg).mpr
    (hasFiniteChartAndRelationFibersAtEveryPoint_of_isReasonableSpace B S hS _ (hf T g))

end AlgebraicGeometry.Space

add_to_stacks 03L4 "being reasonable is stronger than being decent"
  AlgebraicGeometry.Space.isDecent_of_isReasonable

end
