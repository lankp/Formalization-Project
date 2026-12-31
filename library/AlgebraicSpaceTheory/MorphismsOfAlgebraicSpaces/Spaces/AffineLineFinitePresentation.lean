/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineLineFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GlobalFunctionsColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GlobalFunctionsMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAffineLine
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The affine line is locally of finite presentation

## Main results

* `AlgebraicGeometry.Space.isLocallyOfFinitePresentation_affineLineSpace`: the affine line over `S`
  is locally of finite presentation over the terminal algebraic space.

## References

* [Stacks Project, Tag 03XP](https://stacks.math.columbia.edu/tag/03XP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The affine line over `S` is locally of finite presentation over the terminal algebraic space. -/
theorem isLocallyOfFinitePresentation_affineLineSpace :
    IsLocallyOfFinitePresentation B S hS
      (terminal.from (affineLineSpace B S hS).obj) := by
  have hlfp : LocallyOfFinitePresentation
      ((BigFppfOver.toScheme B S hS).map (affineLineToBase B S hS)) :=
    inferInstanceAs (LocallyOfFinitePresentation (AffineSpace PUnit.{u + 1} S ↘ S))
  have hmap := presheaf_yoneda_map_of_inverseImage B S hS
    (P := @LocallyOfFinitePresentation.{u}) inferInstance (affineLineToBase B S hS) hlfp
  have hiso : IsIso (terminal.from
      (yoneda.obj (Over.mk (𝟙 (B.obj hS))) : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)) :=
    isIso_of_isTerminal (isTerminalYonedaTerminalObj B S hS) terminalIsTerminal _
  have hpre : (MorphismProperty.inverseImage (@LocallyOfFinitePresentation.{u})
      (BigFppfOver.toScheme B S hS)).presheaf
      (terminal.from (affineLineSpace B S hS).obj) := by
    have hrw : terminal.from (affineLineSpace B S hS).obj =
        yoneda.map (affineLineToBase B S hS) ≫ terminal.from _ := terminal.hom_ext _ _
    rw [hrw]
    exact MorphismProperty.RespectsIso.postcomp _ _ _ hmap
  refine presheafImpliesHoldsOnEveryEtaleChart_of_etale_precomp B S hS _
    (fun i q hi hq ↦ ?_) _ hpre
  have _ : Etale i := hi
  have _ : LocallyOfFinitePresentation q := hq
  infer_instance

end AlgebraicGeometry.Space

end
