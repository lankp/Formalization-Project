/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineEtaleCartesianModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleFibreProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Sites.Finite
public import Preliminaries.ModulesOnSites.CartesianLocalOnCover
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import SchemeTheory.TopologiesOnSchemes.CartesianModulesOnAffineSite
public import SchemeTheory.TopologiesOnSchemes.CartesianOfGlobalPresentation

/-!
# Coverings in the affine étale site of an algebraic space

## Main results

* `AlgebraicGeometry.Space.finite_and_mem_flatPrecoverage_of_mem_affineEtalePrecoverage`: the
  covering families of the affine étale site are finite and consist of flat morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The covering families of the affine étale site of an algebraic space are finite, and they are
flat coverings of schemes. -/
theorem finite_and_mem_flatPrecoverage_of_mem_affineEtalePrecoverage {U : AffineEtale B S hS F} (P :
    Presieve U)
    (hP : P ∈ AffineEtale.precoverage B S hS F U) :
    P.uncurry.Finite ∧ P.map (AffineEtale.toScheme B S hS F) ∈
      Scheme.precoverage @Flat ((AffineEtale.toScheme B S hS F).obj U) := by
  obtain ⟨E, rfl, hE⟩ := hP
  have := hE.2
  refine ⟨Precoverage.ofArrows_mem_finite _ _, ?_⟩
  rw [← PreZeroHypercover.presieve₀_map]
  obtain ⟨hs, het⟩ := (Scheme.presieve₀_mem_precoverage_iff
    (E.map (AffineEtale.toScheme B S hS F))).1 hE.1.2
  exact (Scheme.presieve₀_mem_precoverage_iff _).2 ⟨hs, fun i ↦ by
    have := het i
    infer_instance⟩

end AlgebraicGeometry.Space

end
