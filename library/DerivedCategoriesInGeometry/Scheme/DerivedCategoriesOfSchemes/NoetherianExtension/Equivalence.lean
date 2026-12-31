/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/NoetherianExtension/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.NoetherianExtension.AffineOpenCompatible

/-!
# The derived category of quasi-coherent modules on a Noetherian scheme

For a Noetherian scheme `X` the comparison functor `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` is an
equivalence ([Stacks, Tag 09T4]).  The derived categories are the standard models.

## Main results

* `DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_isNoetherian`: the statement
  above.

## References

* [Stacks Project, Tag 09T4](https://stacks.math.columbia.edu/tag/09T4)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe u

namespace DCAG.DerivedQCoh

attribute [local instance 10000] HasDerivedCategory.standard


/-- **Complexes of quasi-coherent modules on a Noetherian scheme** ([Stacks, Tag 09T4]). On a
Noetherian scheme the comparison functor `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` is an equivalence. -/
@[stacks 09T4 "the equivalence"]
theorem derivedQuasicoherentComparison_isEquivalence_of_isNoetherian (X : Scheme.{u})
    [IsNoetherian X] : (derivedQuasicoherentComparison.{u + 1} X).IsEquivalence :=
  derivedQuasicoherentComparison_isEquivalence_of_affineOpenCompatible X
    (isAffineOpenPushforwardCompatible_of_isNoetherian X)


end DCAG.DerivedQCoh

end
