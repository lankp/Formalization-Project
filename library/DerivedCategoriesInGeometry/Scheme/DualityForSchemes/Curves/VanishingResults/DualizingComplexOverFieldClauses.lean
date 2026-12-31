/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingComplexOverFieldClauses.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.DualizingComplex
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic

/-!
# The dualizing complex `f^×𝒪_{Spec k}` of a proper scheme of dimension at most one

Let `f : X ⟶ Spec k` be a proper scheme of dimension at most one over a field,
`ω_X^• = f^×(𝒪_{Spec k})` the value at `𝒪_{Spec k}` of the right adjoint of `Rf_*`
([Stacks, Tag 0A9E]) and `ω_X = H^{-1}(ω_X^•)`. Then `ω_X^•` is a dualizing complex and satisfies
clauses (1)–(4) of [Stacks, Tag 0BS2].

## Main results

* `DCAG.Duality.isDualizingComplex_dualizingComplexOverField`: `ω_X^•` is a dualizing complex.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2)
* [Stacks Project, Tag 0FVV](https://stacks.math.columbia.edu/tag/0FVV)
-/

@[expose] public noncomputable section

attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f]

/-- `ω_X^• = f^×(𝒪_{Spec k})` is a dualizing complex on a proper scheme over a field
[Stacks, Tag 0FVV]. -/
@[stacks 0BS2 "the existence assertion: ω_X^• = f^× O_{Spec k} is a dualizing complex"]
theorem isDualizingComplex_dualizingComplexOverField :
    letI := LocallyOfFiniteType.isLocallyNoetherian f
    IsDualizingComplex (dualizingComplexOverField f).obj :=
  isDualizingComplex_relativeDualizingComplex_of_isProper f

end DCAG.Duality
