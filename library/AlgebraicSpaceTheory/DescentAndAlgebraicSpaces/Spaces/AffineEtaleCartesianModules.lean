/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineEtaleCartesianModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleFibreProducts
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPoints
public import SchemeTheory.TopologiesOnSchemes.CartesianModulesOnAffineSite
public import SchemeTheory.TopologiesOnSchemes.CartesianOfGlobalPresentation
public import Preliminaries.ModulesOnSites.CartesianLocalOnCover

/-!
# Quasi-coherent modules on the affine étale site are cartesian

Let `F` be an algebraic space over a scheme `S` contained in a big fppf site `B`. A sheaf of
modules on the affine étale site of `F` over its structure sheaf is *cartesian* when each of its
restriction maps exhibits its target as a base change of its source. A quasi-coherent sheaf of
modules on the affine étale site is cartesian.

## Main results

* `AlgebraicGeometry.Space.affineEtale_covering_finite_flat`: the covering families of the affine
  étale site are finite and flat on the underlying schemes.

## References

* [Stacks Project, Tag 0H04](https://stacks.math.columbia.edu/tag/0H04)
* [Stacks Project, Tag 0H01](https://stacks.math.columbia.edu/tag/0H01)
* [Stacks Project, Tag 0H03](https://stacks.math.columbia.edu/tag/0H03)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The image on underlying schemes of a covering family of affine étale charts is a flat
covering. -/
private theorem presieve₀_map_toScheme_mem_flat {U : AffineEtale B S hS F}
    {E : PreZeroHypercover.{u + 1} U} (hE : AffineEtale.IsCovering B S hS F ⟨U, E⟩) :
    (E.map (AffineEtale.toScheme B S hS F)).presieve₀ ∈
      Scheme.precoverage @Flat ((AffineEtale.toScheme B S hS F).obj U) := by
  obtain ⟨hs, het⟩ := (Scheme.presieve₀_mem_precoverage_iff
    (E.map (AffineEtale.toScheme B S hS F))).mp hE.1.2
  exact (Scheme.presieve₀_mem_precoverage_iff _).mpr
    ⟨hs, fun i => by have := het i; infer_instance⟩

/-- The covering families of the affine étale site of `F` are finite, and on the underlying
schemes they are flat coverings of affine schemes. -/
theorem affineEtale_covering_finite_flat {U : AffineEtale B S hS F} (P : Presieve U)
    (hP : P ∈ AffineEtale.precoverage B S hS F U) :
    P.uncurry.Finite ∧ P.map (AffineEtale.toScheme B S hS F) ∈
      Scheme.precoverage @Flat ((AffineEtale.toScheme B S hS F).obj U) := by
  obtain ⟨E, rfl, hE⟩ := hP
  have := hE.2
  refine ⟨Precoverage.ofArrows_mem_finite _ _, ?_⟩
  rw [← PreZeroHypercover.presieve₀_map]
  exact presieve₀_map_toScheme_mem_flat B S hS F hE

end AlgebraicGeometry.Space

end
