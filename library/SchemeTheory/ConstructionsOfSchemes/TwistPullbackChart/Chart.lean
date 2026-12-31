/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistPullbackChart/Chart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SectionsToProjectiveSpace.Basic

/-!
# The image of a morphism to `ℙⁿ_ℤ` given by sections

A morphism to `ℙⁿ_ℤ` given by functions `t₀, …, tₙ` with `tᵢ = 1` has its image in the `i`-th
standard chart `D₊(Tᵢ)`.

## Main results

* `DCAG.TwistPullbackChart.range_subset_chart`: the morphism to `ℙⁿ_ℤ` of a family that generates
  the unit ideal and has `tᵢ = 1` has its image in the `i`-th standard chart.
* `DCAG.TwistPullbackChart.range_comp_subset_chart`: a morphism `g : X ⟶ ℙⁿ_ℤ` that is given by such
  a family on an open `V` maps `V` into the `i`-th standard chart.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.SectionsToProjectiveSpace

universe u w

namespace DCAG.TwistPullbackChart

/-! ### The twist on the standard open of a degree-one element -/

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Factoring a pinned morphism through the standard chart -/

section Factor

variable {X : Scheme.{u}} {n : ℕ}

/-- The morphism to `ℙⁿ_ℤ` of a family that generates the unit ideal and has `tᵢ = 1` has its image
in the `i`-th standard chart. -/
theorem range_subset_chart {W : Scheme.{u}} (t : Fin (n + 1) → Γ(W, ⊤))
    (ht : Ideal.span (Set.range t) = ⊤) (i : Fin (n + 1)) (hti : t i = 1) :
    Set.range (toProjectiveSpaceAtUniverse t ht).base ⊆
      Set.range (AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n)
        (MvPolynomial.X i)).ι.base := by
  have hpre := preimage_basicOpen t ht i
  rw [hti, Scheme.basicOpen_one] at hpre
  rintro - ⟨x, rfl⟩
  have hx : (toProjectiveSpaceAtUniverse t ht).base x ∈
      AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i) := by
    have hmem : x ∈ toProjectiveSpaceAtUniverse t ht ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X i) := by
      rw [hpre]; trivial
    exact hmem
  exact (Scheme.Opens.range_ι (U := AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n)
    (MvPolynomial.X i))).ge hx

/-- The pinned restriction of `g` to a chart lands inside the standard chart `D₊(Tᵢ)`. -/
theorem range_comp_subset_chart (g : X ⟶ projectiveSpaceAtUniverse.{u} n) (V : X.Opens)
    (t : Fin (n + 1) → Γ(V.toScheme, ⊤)) (ht : Ideal.span (Set.range t) = ⊤)
    (i : Fin (n + 1)) (hti : t i = 1)
    (hpin : V.ι ≫ g = toProjectiveSpaceAtUniverse t ht) :
    Set.range (V.ι ≫ g) ⊆
      Set.range (AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n)
        (MvPolynomial.X i)).ι := by
  rw [hpin]
  exact range_subset_chart t ht i hti

end Factor

end DCAG.TwistPullbackChart
