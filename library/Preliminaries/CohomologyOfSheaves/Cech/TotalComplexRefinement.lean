/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Cech/TotalComplexRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech

/-!
# The total Čech complex of a complex of presheaves

Let `C` be a category with finite products and `U : I → C` a family of objects.  The Čech complex
of `U`, applied to every term of a complex `F^•` of abelian presheaves on `C`, gives a double
complex.  This file constructs its total complex `Tot(Č^•(U, F^•))`.

## Main definitions

* `DCAG.Cech.cechComplexFunctorInt`: the nonnegatively graded Čech complex of a family,
  regarded as a complex indexed by the integers.
* `DCAG.Cech.cechBicomplexFunctor` and `DCAG.Cech.cechTotalComplexFunctor`: the Čech
  construction applied degreewise to a complex of presheaves, and the total complex of the
  resulting bicomplex.

## References

* [Stacks Project, Tag 08BM](https://stacks.math.columbia.edu/tag/08BM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

universe w v u

namespace DCAG.Cech

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]

/-- The Čech complex of a family, extended by zero from nonnegative degrees to an
integer-indexed cochain complex. -/
noncomputable def cechComplexFunctorInt {I : Type w} (U : I → C) :
    (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ CochainComplex AddCommGrpCat.{w} ℤ :=
  CategoryTheory.cechComplexFunctor U ⋙
    embeddingUpNat.extendFunctor AddCommGrpCat.{w}

/-- Applying the integer-indexed Čech complex degreewise to a complex of presheaves, with the
Čech degree placed first. -/
noncomputable def cechBicomplexFunctor {I : Type w} (U : I → C)
    [(CategoryTheory.cechComplexFunctor (A := AddCommGrpCat.{w}) U).PreservesZeroMorphisms] :
    CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ℤ ⥤
      HomologicalComplex₂ AddCommGrpCat.{w} (up ℤ) (up ℤ) :=
  (CategoryTheory.cechComplexFunctor U ⋙
      embeddingUpNat.extendFunctor AddCommGrpCat.{w}).mapHomologicalComplex (up ℤ) ⋙
    HomologicalComplex₂.flipFunctor AddCommGrpCat.{w} (up ℤ) (up ℤ)

/-- The functor sending a complex of presheaves to the total complex of its Čech bicomplex. -/
noncomputable def cechTotalComplexFunctor {I : Type w} (U : I → C)
    [(CategoryTheory.cechComplexFunctor (A := AddCommGrpCat.{w}) U).PreservesZeroMorphisms]
    [∀ (K : HomologicalComplex₂ AddCommGrpCat.{w} (up ℤ) (up ℤ)), K.HasTotal (up ℤ)] :
    CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ℤ ⥤ CochainComplex AddCommGrpCat.{w} ℤ :=
  cechBicomplexFunctor U ⋙
    HomologicalComplex₂.totalFunctor AddCommGrpCat.{w} (up ℤ) (up ℤ) (up ℤ)

end DCAG.Cech
