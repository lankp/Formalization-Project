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
# Smooth morphisms of relative dimension `d`

Stacks Definition 02G2: a morphism of schemes `f : X ⟶ S` is smooth of relative dimension `d` if
`f` is smooth and the sheaf of relative differentials `Ω_{X/S}` is finite locally free of
constant rank `d`. Mathlib's `AlgebraicGeometry.SmoothOfRelativeDimension d f` is instead defined
chart-wise: every point of `X` lies in an affine chart on which the map of coordinate rings is
standard smooth of relative dimension `d`, i.e. has a submersive presentation with `d` more
variables than relations. This file states the Stacks notion and proves the two agree.

## Implementation notes

Finite local freeness of rank `d` is the Tag 01C6 class
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank`.

On an affine chart on which the map of coordinate rings is standard smooth with a submersive
presentation of dimension `n`, the sheaf `Ω_{X/S}` is free of rank `n`
(`AlgebraicGeometry.exists_restrict_relativeDifferentials_iso_free`). This gives the forward
direction. For the converse, a smooth morphism has standard smooth charts around every point; on
such a chart `Ω_{X/S}` is free of the dimension `n` of the presentation and also finite locally
free of rank `d`, so comparing the ranks of its stalk at a point of the chart over the local ring,
which is nonzero, gives `n = d`.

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
