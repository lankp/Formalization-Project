/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiCoveringOfOpenCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Open covers of a scheme as coverings of its presheaf

An open cover of a scheme `T` of the big fppf site gives a Zariski covering of the algebraic space
of `T`, and so an fppf covering.

## Main results

* `AlgebraicGeometry.Space.isZariskiCovering_yoneda_of_openCover`
* `AlgebraicGeometry.Space.isFppfCovering_yoneda_of_openCover`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 041G, 0DFC
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 041G.** An open cover of a scheme of the big fppf site gives a Zariski covering of the
presheaf of the scheme. -/
@[stacks 041G "an open cover of an object of the site"]
theorem isZariskiCovering_yoneda_of_openCover
    {I : Type v} {T : BigFppfOver B S hS} (X : I → BigFppfOver B S hS) (g : ∀ i, X i ⟶ T)
    (hopen : ∀ i, _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (g i)))
    (hcov : ∀ x : (BigFppfOver.toScheme B S hS).obj T,
      ∃ i, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (g i))) :
    IsZariskiCovering B S hS I (fun i ↦ yoneda.obj (X i)) (fun i ↦ yoneda.map (g i)) := by
  refine ⟨fun i ↦ ?_, fun x ↦ ?_⟩
  · have _ := inverseImage_isStableUnderBaseChange B S hS
      (P := (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u}))
      inferInstance
    exact (MorphismProperty.relative_map_iff
      (P := MorphismProperty.inverseImage
        (@_root_.AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))).2 (hopen i)
  · obtain ⟨i, y, hy⟩ := hcov (pointsToScheme B S hS T x)
    obtain ⟨w, rfl⟩ := surjective_pointsToScheme B S hS (X i) y
    exact ⟨i, w, injective_pointsToScheme B S hS T
      ((pointsToScheme_pointsMap_yoneda B S hS (g i) w).trans hy)⟩

/-- **Stacks 0DFC.** An open cover of a scheme of the big fppf site gives an fppf covering of the
presheaf of the scheme. -/
@[stacks 0DFC "an open cover of an object of the site"]
theorem isFppfCovering_yoneda_of_openCover
    {I : Type v} {T : BigFppfOver B S hS} (X : I → BigFppfOver B S hS) (g : ∀ i, X i ⟶ T)
    (hopen : ∀ i, _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (g i)))
    (hcov : ∀ x : (BigFppfOver.toScheme B S hS).obj T,
      ∃ i, x ∈ Set.range ((BigFppfOver.toScheme B S hS).map (g i))) :
    IsFppfCovering B S hS (fun i ↦ yoneda.obj (X i)) (fun i ↦ yoneda.map (g i)) :=
  isFppfCovering_of_isZariskiCovering B S hS (isAlgebraicSpace_yoneda B S hS T)
    (fun i ↦ isAlgebraicSpace_yoneda B S hS (X i))
    (isZariskiCovering_yoneda_of_openCover B S hS X g hopen hcov)

end AlgebraicGeometry.Space

end
