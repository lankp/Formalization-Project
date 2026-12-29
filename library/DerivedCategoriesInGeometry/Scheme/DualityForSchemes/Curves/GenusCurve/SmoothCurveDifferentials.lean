/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/SmoothCurveDifferentials.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.GenusCurve.DualizingDegree
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafSmoothCurve
public import SchemeTheory.AlgebraicCurves.F6Rank136.SmoothIsNodal
public import SchemeTheory.Varieties.Curve.SmoothRelativeDimension
public import SchemeTheory.Varieties.EulerCharIso.Basic

/-!
# Differentials on a smooth proper curve

Let `X` be a smooth proper curve over a field `k` with `H⁰(X, 𝒪_X) = k`, and let `g` be its genus.
Then `dim_k H⁰(X, Ω_{X/k}) = g` and `deg(Ω_{X/k}) = 2g - 2` ([Stacks, Tag 0C1A]).

## Main results

All in the namespace `AlgebraicGeometry`.

* `finrank_cohomologyOverField_zero_relativeDifferentials_eq_genus`: `dim_k H⁰(X, Ω_{X/k}) = g`.

## Implementation notes

The proof is that of the source: `Ω_{X/k} ≅ ω_X` by clause (6) of [Stacks, Tag 0BS2]
(`DCAG.Duality.nonempty_dualizingSheafOverField_iso_relativeDifferentials`), so the two formulas
are `dim_k H⁰(X, ω_X) = g` ([Stacks, Tag 0BY8]) and `deg(ω_X) = 2g - 2` ([Stacks, Tag 0C19]).
Invertibility of `ω_X`, which the latter needs, comes from that of `Ω_{X/k}`
([Stacks, Tags 02G1, 0B8M]).

## References

* [Stacks Project, Tag 0C1A](https://stacks.math.columbia.edu/tag/0C1A)
* [Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2)
* [Stacks Project, Tag 0C19](https://stacks.math.columbia.edu/tag/0C19)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (pX : X ⟶ Spec (.of k)) [IsCurve k pX]
  [Smooth pX] [IsProper pX]

/-- **`dim_k H⁰(X, Ω_{X/k}) = g`** for a smooth proper curve `X` over `k` with
`H⁰(X, 𝒪_X) = k`: `Ω_{X/k} ≅ ω_X` and `dim_k H⁰(X, ω_X) = g` ([Stacks, Tag 0BY8]). -/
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

end
