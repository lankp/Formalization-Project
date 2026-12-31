/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomBicomplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Data.Int.Interval
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Hom bicomplex of two cochain complexes

## Main definitions

* `CochainComplex.homBicomplex`: for complexes `K` and `I` of an abelian category, the bicomplex of
  groups with the term `Hom(K⁻ᵖ, Iᑫ)` in degree `(p, q)`.

## References

* [Stacks Project, Tag 07AA](https://stacks.math.columbia.edu/tag/07AA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The bicomplex of two complexes `K` and `I` with the term `Hom(K⁻ᵖ, Iᑫ)` in degree `(p, q)`. -/
noncomputable def homBicomplex (K I : CochainComplex C ℤ) :
    HomologicalComplex₂ AddCommGrpCat (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (((preadditiveCoyoneda (C := C)).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj
    ((CochainComplex.opEquivalence C).functor.obj (op K))).obj I

end CochainComplex
