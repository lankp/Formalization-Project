/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomBicomplexCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.DerivedCategories.DerivedCategory.Opposite
public import Preliminaries.DerivedCategories.HomBicomplexExt
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Hom complex from an object

## Main definitions

* `CochainComplex.HomBicomplex.homComplexSingleIso`: for an object `M` and a complex `I`, the Hom
  complex from `M[0]` to `I` is the complex with the terms `Hom(M, Iⁱ)`.

## References

* [Stacks Project, Tag 07AA](https://stacks.math.columbia.edu/tag/07AA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CochainComplex

namespace HomBicomplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The Hom complex from the object `M` in degree `0` to a complex `I` is isomorphic to the complex
with the terms `Hom(M, Iⁱ)`. -/
def homComplexSingleIso (M : C) (I : CochainComplex C ℤ) :
    ((CochainComplex.singleFunctor C 0).obj M).HomComplex I ≅
      ((preadditiveCoyoneda.obj (op M)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (CochainComplex.HomComplex.Cochain.fromSingleEquiv (X := M) (K := I)
      (p := 0) (q := i) (n := i) (by lia)).toAddCommGrpIso) ?_
  rintro i _ rfl
  ext x
  obtain ⟨f, rfl⟩ := CochainComplex.HomComplex.Cochain.fromSingleMk_surjective x i (by lia)
  change (preadditiveYoneda.map (I.d i (i + 1))).app (op M)
      (CochainComplex.HomComplex.Cochain.fromSingleEquiv (X := M) (K := I)
        (p := 0) (q := i) (n := i) (by lia)
        (CochainComplex.HomComplex.Cochain.fromSingleMk (X := M) (K := I) f (by lia))) =
    CochainComplex.HomComplex.Cochain.fromSingleEquiv (X := M) (K := I)
      (p := 0) (q := i + 1) (n := i + 1) (by lia)
      (CochainComplex.HomComplex.δ i (i + 1)
        (CochainComplex.HomComplex.Cochain.fromSingleMk (X := M) (K := I) f (by lia)))
  simp only [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk (X := M) (K := I) f (by lia)
    (i + 1) (i + 1) (by lia)]
  change f ≫ I.d i (i + 1) = _
  rw [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]

end HomBicomplex

end CochainComplex

end
