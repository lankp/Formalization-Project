/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/RelativeDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsLocallyFree

/-!
# Differentials of a smooth morphism of relative dimension `d`

Mathlib's `AlgebraicGeometry.SmoothOfRelativeDimension d f` asks for charts on which the map of
coordinate rings is standard smooth of relative dimension `d`. For such an `f : X ⟶ S` the sheaf
`Ω_{X/S}` of relative differentials is finite locally free of rank `d`: on a chart it is free of
that rank, by `AlgebraicGeometry.exists_restrict_relativeDifferentials_iso_free`. The Stacks Project
takes this, with smoothness, as the definition ([Stacks, Tag 02G2]).

## Implementation notes

Finite local freeness of rank `d` is `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank`
([Stacks, Tag 01C6]).

## References

* [Stacks Project, Tag 02G2](https://stacks.math.columbia.edu/tag/02G2)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- If `f` is smooth of relative dimension `d` in the chart-wise sense, its sheaf of relative
differentials is finite locally free of rank `d`. -/
theorem isFiniteLocallyFreeOfRank_relativeDifferentials (d : ℕ) (f : X ⟶ S)
    [SmoothOfRelativeDimension d f] :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (R := X.ringCatSheaf) (Scheme.Hom.relativeDifferentials f) d := by
  rw [← Scheme.Modules.isFiniteLocallyFreeOfRank_iff]
  intro x
  obtain ⟨V, hV, U, hU, hxU, hUV, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := f) x
  obtain ⟨ρ, _, hcard, ⟨e⟩⟩ := exists_restrict_relativeDifferentials_iso_free f hU hV hUV hstd
  exact ⟨U, hxU, ⟨e ≪≫ (SheafOfModules.freeFunctor (R := (U : Scheme.{u}).ringCatSheaf)).mapIso
    ((Finite.equivFinOfCardEq hcard).trans Equiv.ulift.symm).toIso⟩⟩

end AlgebraicGeometry

end
