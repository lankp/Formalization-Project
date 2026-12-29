/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/BifunctorSingleShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorSingleSecondFactor

/-!
# A bifunctor against a second factor concentrated in an arbitrary degree

Let `F : A ⥤ B ⥤ D` be a bifunctor, additive in each variable, between abelian categories, let
`K` be a cochain complex of objects of `A` and let `M` be an object of `B` placed in the degree
`q`.  The resulting double complex is concentrated in the row `q`, where it is the termwise
complex `p ↦ F(K^p, M)`, so its total complex is the shift by `-q` of that termwise complex.
This module records that identification together with its value on the one summand of each total
degree that does not vanish.

For `q = 0` the shift disappears and the identification is
`CochainComplex.KFlatBifunctor.totalSingleIso`; this module is the same statement for an
arbitrary `q`, which is what the dévissage of [Stacks, Tag 0944] needs in order to compare
`Tot(K ⊗_𝒪 𝒪[q])` with `K⟦-q⟧` rather than with `K`.

## Main definitions

* `CochainComplex.KFlatBifunctor.totalSingleShiftIso`: `Tot(F(K, M[q])) ≅ (p ↦ F(K^p, M))⟦-q⟧`.

## Implementation notes

**The sign.**  `DCAG.TotalSingleRow.totalSingleRowUnit` carries the sign `(-1)^{qn}` in
degree `n`, because the differential of a total complex concentrated in one row is that of the
row with no sign while the differential of a shift by `-q` carries `(-1)^q`; see the
implementation notes of `library/Preliminaries/DerivedCategories/TotalSingleRow.lean`.  That sign
therefore
appears in both statements below.  It is harmless downstream: a coherence between two such
identifications in the same degree and the same `q` carries it on both sides, where
`Int.units_mul_self` cancels it.

**The index of the nonvanishing summand is written out.**  Both statements name the first index
of that summand as `n + -q`, which is the spelling the degree-`n` term of a shift by `-q` carries
on the nose (`CochainComplex.shiftFunctor_obj_X'`).  Taking it as a separate variable together
with the equation it satisfies, as `DerivedPullbackTensorRightUnitor.lean` (in
`library/Preliminaries/CohomologyOnSites/DerivedPullback/`) does for the comparison of a
single row, is not possible here: the source of the identification
is the degree-`n` term of that shift, so a variable index makes the statement ill-typed.

## References

* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
* [Stacks Project, Tag 0944](https://stacks.math.columbia.edu/tag/0944)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.KFlatBifunctor

open DCAG.TotalSingleRow

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

/-- **A second factor concentrated in the degree `q` makes the total complex a shift of the
termwise one.**  `Tot(F(K, M[q]))` is `(p ↦ F(K^p, M))⟦-q⟧`. -/
def totalSingleShiftIso (K : CochainComplex A ℤ) (M : B) (q : ℤ) :
    HomologicalComplex.mapBifunctor K
        ((HomologicalComplex.single B (ComplexShape.up ℤ) q).obj M) F (ComplexShape.up ℤ) ≅
      (CategoryTheory.shiftFunctor (CochainComplex D ℤ) (-q)).obj (rowComplex F K M) :=
  letI e := mapBifunctorSingleIso F K M q
  letI _hT : (singleRow (rowComplex F K M) q).HasTotal (ComplexShape.up ℤ) :=
    HomologicalComplex₂.hasTotal_of_iso e _
  HomologicalComplex₂.total.mapIso e (ComplexShape.up ℤ) ≪≫
    (@asIso _ _ _ _ (totalSingleRowUnit (rowComplex F K M) q)
      (isIso_totalSingleRowUnit (rowComplex F K M) q)).symm

end CochainComplex.KFlatBifunctor

end
