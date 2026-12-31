/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/FiniteLocallyFreeDescent/Fpqc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.Descent.ModuleFiniteness.Flat
public import SchemeTheory.Descent.Modules.FpqcFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeDescent.FlatFinitePresentation

/-!
# Fpqc descent of finite local freeness

## Main results

* `AlgebraicGeometry.isFiniteLocallyFree_of_pullback_fpqcCover`: a quasi-coherent module on a scheme
  is finite locally free if its pullbacks to the members of an fpqc covering are.

## References

* [Stacks Project, Tag 05B2](https://stacks.math.columbia.edu/tag/05B2)
-/

@[expose] public section

open CategoryTheory RingedSpaceModuleAdjunction

universe u v

namespace AlgebraicGeometry

/-- Let `M` be a quasi-coherent module on a scheme `X` and let
`𝒰` be an fpqc covering of `X`. If the pullback of `M` to every member of `𝒰` is finite locally
free, then `M` is finite locally free. -/
@[stacks 05B2, sga "1 VIII 1.10" "finite locally free"]
theorem isFiniteLocallyFree_of_pullback_fpqcCover {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] (𝒰 : X.Cover.{v} Scheme.fpqcPrecoverage)
    (h : ∀ i, SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      ((Scheme.Modules.pullback (𝒰.f i)).obj M)) :
    SheafOfModules.IsFiniteLocallyFree.{u, u, u} M := by
  have hlocal (i) := (SheafOfModules.isFiniteLocallyFree_iff_isFlat_and_isFinitePresentation
    ((Scheme.Modules.pullback (𝒰.f i)).obj M)).mp (h i)
  have hfp : M.IsFinitePresentation :=
    isFinitePresentation_of_pullback_fpqcCover M 𝒰 fun i ↦ (hlocal i).2
  exact (SheafOfModules.isFiniteLocallyFree_iff_isFlat_and_isFinitePresentation M).mpr
    ⟨isFlat_of_pullback_fpqc 𝒰.f 𝒰.mem₀ M fun i ↦ (hlocal i).1, hfp⟩

end AlgebraicGeometry
