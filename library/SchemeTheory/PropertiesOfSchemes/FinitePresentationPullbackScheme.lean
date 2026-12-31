/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/FinitePresentationPullbackScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback

/-!
# Pullback of modules of finite presentation on schemes

## Main results

* `DCAG.Modules.isFinitePresentation_pullback`: the pullback of a module of finite presentation is
  of finite presentation; `DCAG.SheafOfModules.modulePullback_isFinitePresentation` for schemes.
* `DCAG.Modules.isQuasicoherent_of_isFinitePresentation`: a module of finite presentation is
  quasi-coherent.

## References

* [Stacks Project, Tag 01BQ](https://stacks.math.columbia.edu/tag/01BQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The pullback of a module of finite presentation along a morphism of schemes is of finite
presentation ([Stacks, Tag 01BQ]). -/
theorem isFinitePresentation_pullback (M : Y.Modules) (hM : M.IsFinitePresentation) :
    ((Scheme.Modules.pullback f).obj M).IsFinitePresentation :=
  @DCAG.SheafOfModules.modulePullback_isFinitePresentation
    X.toLocallyRingedSpace.toRingedSpace Y.toLocallyRingedSpace.toRingedSpace
    f.toLRSHom.toShHom M hM

/-- The pullback of a module of finite presentation is of finite presentation, as an instance. -/
instance instIsFinitePresentationPullbackObj (M : Y.Modules) [h : M.IsFinitePresentation] :
    ((Scheme.Modules.pullback f).obj M).IsFinitePresentation :=
  isFinitePresentation_pullback f M h

variable {f}

/-- A module of finite presentation on a scheme is quasi-coherent.  Mathlib's instance is not found
for `X.Modules`, since a universe is left open. -/
theorem isQuasicoherent_of_isFinitePresentation (ℱ : X.Modules) [h : ℱ.IsFinitePresentation] :
    ℱ.IsQuasicoherent := by
  obtain ⟨σ, -⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData ℱ (self := h)
  exact σ.isQuasicoherent

end DCAG.Modules
