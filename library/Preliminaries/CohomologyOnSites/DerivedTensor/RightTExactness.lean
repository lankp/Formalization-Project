/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/RightTExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.DerivedCategories.DerivedCategory.UniformUpperBounds
import Preliminaries.Tags.StacksAttribute

/-!
# Right t-exactness of a derived tensor product datum on a ringed site

Let `(C, O)` be a ringed site and `T` a derived tensor product on `D(O)` in the sense of
`DCAG.SheafOfModules.DerivedTensorProduct`. If the cohomology of `K` vanishes above `a` and
that of `L` vanishes above `b`, then the cohomology of `K ⊗^L_O L` vanishes above `a + b`.

## Main definitions

* `DCAG.SheafOfModules.DerivedTensorProduct.toRingedSiteDerivedTensorProduct`: a derived
  tensor product datum read as one over the structure sheaf alone.

## Implementation notes

Right t-exactness is proved in `DCAG.DerivedTensor.RingedSite.isLE_derivedTensorProduct`, for
the derived tensor product datum of `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct`,
which is indexed by the structure sheaf rather than by the ringed site and whose K-flatness
hypotheses are spelled `DCAG.SheafOfModules.KFlat` rather than
`DCAG.SheafOfModules.IsKFlat`. The two spellings of K-flatness are the same abbreviation, so
the two structures have definitionally equal fields and
`toRingedSiteDerivedTensorProduct` copies them across; that is all that is needed to make the
result available in the interface the Tor-amplitude development is stated against.

The universes are all equal, as they are for right t-exactness itself; the derived category's
own hom universe stays independent.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u d

namespace DCAG.SheafOfModules.DerivedTensorProduct

variable {X : RingedSite.{u, u, u}}
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, u, u} X)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, u, u} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-- A derived tensor product on `D(O)` read as a derived tensor product over the structure
sheaf of the ringed site. The two packagings differ only in which of two equal abbreviations
spells K-flatness, so every field is carried across unchanged. -/
def toRingedSiteDerivedTensorProduct (T : DerivedTensorProduct.{u, u, u, d} X) :
    DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.{d, u} X.O where
  tensor := T.tensor
  comparison := T.comparison
  comparison_naturality := T.comparison_naturality
  comparisonRight := T.comparisonRight
  comparisonRight_naturality := T.comparisonRight_naturality
  comparisonRight_eq_comparison := T.comparisonRight_eq_comparison
  comparisonLeft := T.comparisonLeft
  comparisonLeft_naturality := T.comparisonLeft_naturality
  comparisonLeft_eq_comparison := T.comparisonLeft_eq_comparison
  toTensor := T.toTensor
  toTensor_naturality := T.toTensor_naturality
  toTensor_eq_comparisonRight := T.toTensor_eq_comparisonRight
  toTensor_eq_comparisonLeft := T.toTensor_eq_comparisonLeft
  commShift₂ := T.commShift₂
  exact_left := T.exact_left
  exact_right := T.exact_right
  toTensor_commShift₂ := T.toTensor_commShift₂

end DCAG.SheafOfModules.DerivedTensorProduct

end
