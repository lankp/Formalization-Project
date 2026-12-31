/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionStructureSheafPushforwardDictionary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ModulesOnSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafDirectImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MorphismKernelIdealShortExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# Finite presentation and flatness of closed subspaces

Let $i \colon Z \to X$ be a closed immersion of algebraic spaces.

## Main results

*
  `Space.isFinitePresentation_of_isFinitePresentationOnSite_structureSheafPushforward`:
  `i` is of finite presentation if $i_*\mathcal{O}_Z$ is a module of finite presentation.
* `AlgebraicGeometry.Space.isFlat_comp_of_isFlatOver_structureSheafPushforward`: `Z` is flat over
  `T` if $i_*\mathcal{O}_Z$ is.

## References

* [Stacks Project, Tag 082T](https://stacks.math.columbia.edu/tag/082T)
* [Stacks Project, Tag 084Q](https://stacks.math.columbia.edu/tag/084Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Z T : AlgebraicSpaces B S hS}

/-- A closed immersion `i : Z ⟶ X` is of finite presentation if $i_*\mathcal{O}_Z$ is an
$\mathcal{O}_X$-module of finite presentation. -/
theorem isFinitePresentation_of_isFinitePresentationOnSite_structureSheafPushforward
    (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    (h : (structureSheafPushforward B S hS i).IsFinitePresentationOnSite) :
    IsFinitePresentation B S hS i.hom := by
  have : ∀ (U : (smallEtaleRingedSite B S hS X.1 X.2).C)
      (N : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O).over U)),
      Small.{u, u + 1} N.sections :=
    fun _ N ↦ _root_.SheafOfModules.small_sections_of_isTerminal Over.mkIdTerminal N
  have hker : SheafOfModules.IsFiniteTypeOnSite (kernelIdealSheaf B S hS i).toSheafOfModules :=
    DCAG.SheafOfModules.isFiniteTypeOnSite_X₁_of_shortExact_of_small
      (S := kernelIdealShortComplex B S hS i)
      (kernelIdealShortComplex_shortExact B S hS i hi)
      (isFiniteTypeOnSite_unit_structureRingSheaf B S hS X) h
  exact (isFinitePresentation_iff_isFiniteTypeOnSite_kernelIdealSheaf B S hS i hi).2 hker

/-- For a closed immersion `i : Z ⟶ X` and a morphism `X ⟶ T`, `Z` is flat over `T` if
$i_*\mathcal{O}_Z$ is flat over `T`. -/
theorem isFlat_comp_of_isFlatOver_structureSheafPushforward (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (p : X ⟶ T)
    (h : IsFlatOver B S hS X.2 p.hom (structureSheafPushforward B S hS i)) :
    IsFlat B S hS (i ≫ p).hom := by
  have : (chartDirectImage.{u, u} B S hS i hi
      (structureSheafModule B S hS Z)).IsQuasicoherentOnSite :=
    SheafOfModules.IsQuasicoherentOnSite.of_iso
      (modulePushforwardIsoChartDirectImage B S hS i hi _)
      (isQuasicoherentOnSite_structureSheafPushforward B S hS i hi)
  exact isFlat_comp_of_isFlatOver_chartDirectImage B S hS i hi p
    (IsFlatOver.of_iso B S hS X.2 (modulePushforwardIsoChartDirectImage B S hS i hi _) h)

end AlgebraicGeometry.Space

end
