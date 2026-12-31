/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CurvesH01Inputs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleChartGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpGlobalFunctions
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# Pullback of global functions to the space of a scheme

## References

* [Stacks Project, Tag 0E6I](https://stacks.math.columbia.edu/tag/0E6I)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For a morphism `f : Z ⟶ U₀` to the space of a scheme, the pullback of global functions is
`terminalChartPullback` at the identity chart of `U₀`. -/
theorem globalFunctionsMap_eq_terminalChartPullback {Z : AlgebraicSpaces B S hS}
    (U₀ : BigFppfOver B S hS) (f : Z ⟶ (schemeSpaceFunctor B S hS).obj U₀)
    (hV : IsIso ((comparisonFunctor B S hS ((schemeSpaceFunctor B S hS).obj U₀)).obj
      (idEtaleChart B S hS U₀)).1.hom)
    (s : globalFunctions' B S hS (yoneda.obj U₀)) :
    globalFunctionsMap B S hS f s =
      terminalChartPullback B S hS f (idEtaleChart B S hS U₀) hV
        (globalFunctionsYonedaRingEquiv B S hS U₀ s) := by
  refine Subtype.ext (funext fun U ↦ ?_)
  let j := terminalChartIndex B S hS f (idEtaleChart B S hS U₀) hV U.unop
  have hψ : yoneda.map (chartBaseChangeMap B S hS f (idEtaleChart B S hS U₀) j) ≫
      ((SmallEtale.inclusion B S hS (yoneda.obj U₀)).obj (idEtaleChart B S hS U₀)).hom =
        ((SmallEtale.inclusion B S hS Z.obj).obj U.unop).hom ≫ f.hom := by
    refine (congrArg (· ≫ ((SmallEtale.inclusion B S hS (yoneda.obj U₀)).obj
      (idEtaleChart B S hS U₀)).hom) (yoneda_map_chartBaseChangeMap B S hS f _ j)).trans ?_
    let cV := (comparisonFunctor B S hS ((schemeSpaceFunctor B S hS).obj U₀)).obj
      (idEtaleChart B S hS U₀)
    change ((j.hom.unop.hom.left ≫ (spacesBaseChange B S hS f).projection.app cV) ≫
      cV.1.hom).hom = _
    rw [Category.assoc, ((spacesBaseChange B S hS f).isPullback cV).w, ← Category.assoc,
      Over.w j.hom.unop.hom]
    rfl
  exact globalFunctionsMap_val_chart B S hS f (idEtaleChart B S hS U₀) U.unop _ hψ s

end Space

end AlgebraicGeometry
