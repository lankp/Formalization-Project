/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/SmoothCurveDifferentials.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.GenusCurve.DualizingDegree
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafHom
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafSmoothCurve
public import SchemeTheory.Descent.ZariskiModuleChartComparison
public import SchemeTheory.Varieties.Curve.SmoothRelativeDimension

/-!
# Differentials on a smooth proper curve

Let `X` be a smooth proper curve over a field `k` with `H⁰(X, 𝒪_X) = k`, and let `g` be its genus.
Then `dim_k H⁰(X, Ω_{X/k}) = g` and `deg(Ω_{X/k}) = 2g - 2` [Stacks, Tag 0C1A].

## Main results

* `finrank_cohomologyOverField_zero_relativeDifferentials_eq_genus`: `dim_k H⁰(X, Ω_{X/k}) = g`.

## References

* [Stacks Project, Tag 0BY8](https://stacks.math.columbia.edu/tag/0BY8)
* [Stacks Project, Tag 0C1A](https://stacks.math.columbia.edu/tag/0C1A)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (pX : X ⟶ Spec (.of k)) [IsCurve k pX]
  [Smooth pX] [IsProper pX]

/-- `dim_k H⁰(X, Ω_{X/k}) = g` for a smooth proper curve `X` over `k` with `H⁰(X, 𝒪_X) = k`:
`Ω_{X/k} ≅ ω_X` and `dim_k H⁰(X, ω_X) = g` [Stacks, Tag 0BY8]. -/
theorem finrank_cohomologyOverField_zero_relativeDifferentials_eq_genus
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ pX.appTop)] :
    Module.finrank k (cohomologyOverField k pX (Scheme.Hom.relativeDifferentials pX) 0) =
      genus pX := by
  have := smoothOfRelativeDimension_one_of_isCurve k pX
  rw [← finrank_cohomologyOverField_eq_of_iso k pX
    (DCAG.Duality.nonempty_dualizingSheafOverField_iso_relativeDifferentials pX).some 0]
  exact DCAG.Duality.finrank_cohomologyOverField_zero_dualizingSheafOverField pX
    (le_of_eq (IsCurve.topologicalKrullDim_eq_one (f := pX)))

end AlgebraicGeometry
