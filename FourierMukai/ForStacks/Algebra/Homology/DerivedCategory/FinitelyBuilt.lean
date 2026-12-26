/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.TStructure.FinitelyBuilt
public import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategoryCone
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-!
# Bounded objects of a derived category are finitely built by their cohomology

Let `A` be an abelian category.  A bounded object `K` of `D(A)` belongs to the smallest thick
subcategory of `D(A)` which contains the cohomology objects `H^i(K)`, placed in degree `0`.

## Main definitions

* `DerivedCategory.cohomologyIsoSingleHomology`: the cohomology functor of the standard t-structure
  is `K ↦ H^n(K)`, placed in degree `0`.

## Main results

* `DerivedCategory.triangEnvelope_singleFunctor_homology`: `K` is finitely built by its cohomology
  objects.
* `DerivedCategoryB.isBounded_singleFunctor_obj`: an object placed in one degree is bounded.

## References

* [GVLMRP25] Lemma 2.5
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated DerivedCategoryB

namespace DerivedCategory

universe w v u

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

variable (A) in
/-- The `n`-th cohomology functor of the standard t-structure of `D(A)` is `K ↦ H^n(K)`, placed in
degree `0`. -/
def cohomologyIsoSingleHomology (n : ℤ) :
    TStructure.t.cohomology n ≅ homologyFunctor A n ⋙ singleFunctor A 0 :=
  TStructure.t.cohomologyIso n ≪≫
    Functor.isoWhiskerLeft (shiftFunctor (DerivedCategory A) n)
      (truncGELTIsoHomologyFunctorCompSingleFunctor 0) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((homologyFunctor A 0).shiftIso n 0 n (by lia)) (singleFunctor A 0)

/-- A bounded object `K` of `D(A)` is finitely built by its cohomology objects `H^i(K)`, placed in
degree `0`: it belongs to the smallest thick subcategory which contains them.  This is
`CategoryTheory.Triangulated.TStructure.triangEnvelope_cohomology` for the standard t-structure. -/
theorem triangEnvelope_singleFunctor_homology {K : DerivedCategory A} (hK : IsBounded K) :
    (ObjectProperty.ofObj fun i : ℤ ↦
      (singleFunctor A 0).obj ((homologyFunctor A i).obj K)).triangEnvelope K := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hK
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_ K (TStructure.t.triangEnvelope_cohomology
    ⟨⟨a, (isGE_iff K a).2 ha⟩, b, (isLE_iff K b).2 hb⟩)
  rintro _ ⟨i⟩
  exact ObjectProperty.prop_of_iso _ ((cohomologyIsoSingleHomology A i).app K).symm
    (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.ofObj_apply _ i))

/-- An object placed in one degree is cohomologically bounded. -/
theorem _root_.DerivedCategoryB.isBounded_singleFunctor_obj (n : ℤ) (M : A) :
    IsBounded ((singleFunctor A n).obj M) :=
  ⟨⟨n, fun _ hi ↦ isZero_of_isGE _ n _ hi⟩, ⟨n, fun _ hi ↦ isZero_of_isLE _ n _ hi⟩⟩

end DerivedCategory
