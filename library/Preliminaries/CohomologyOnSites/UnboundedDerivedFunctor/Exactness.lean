/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/UnboundedDerivedFunctor/Exactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness

/-!
# The unbounded right derived functor of a triangulated functor is triangulated

Let `B` be an abelian category with K-injective resolutions and `F : K(B) ⥤ D` a triangulated
functor on its homotopy category. Then every right derived functor `RF : D(B) ⥤ D` of `F` is
triangulated, for the compatibility with shifts that it has by its universal property.

## Main results

* `DCAG.DerivedFunctor.isTriangulated_of_isRightDerivedFunctor`: this statement.

## References

* [Stacks Project, Tag 014A](https://stacks.math.columbia.edu/tag/014A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.DerivedFunctor

/-- Let every complex over `B` have a K-injective resolution. Then every right derived functor of a
triangulated functor `F : K(B) ⥤ D` with respect to the quasi-isomorphisms is triangulated. -/
theorem isTriangulated_of_isRightDerivedFunctor
    {B D : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (hB : ∀ K : CochainComplex B ℤ, ∃ (I : CochainComplex B ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (F : HomotopyCategory B (ComplexShape.up ℤ) ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated]
    (RF : DerivedCategory B ⥤ D) (α : F ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))] :
    letI := Functor.IsRightDerivedFunctor.commShift RF α
      (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)) ℤ
    RF.IsTriangulated := by
  let _ := Functor.IsRightDerivedFunctor.commShift RF α
    (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)) ℤ
  have hα := (F.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    hB).2 DerivedCategory.Qh RF α
  have reps (X : DerivedCategory B) : ∃ I : CochainComplex B ℤ,
      I.IsKInjective ∧
        Nonempty (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj I) ≅ X) := by
    obtain ⟨I, f, hI, hf⟩ := hB (DerivedCategory.Q.objPreimage X)
    exact ⟨I, hI, ⟨(DerivedCategory.quotientCompQhIso B).app I ≪≫
      (asIso (DerivedCategory.Q.map f)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso X⟩⟩
  refine Functor.isTriangulated_of_leftExtension RF α fun X Y f ↦ ?_
  obtain ⟨I, hI, ⟨eI⟩⟩ := reps X
  obtain ⟨J, hJ, ⟨eJ⟩⟩ := reps Y
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj I) J).surjective (eI.hom ≫ f ≫ eJ.inv)
  obtain ⟨Z, k, δ, hT⟩ := distinguished_cocone_triangle g
  obtain ⟨Z, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  have hZ : CochainComplex.IsKInjective Z := by
    rw [CochainComplex.isKInjective_iff_rightOrthogonal]
    exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hT
      (CochainComplex.IsKInjective.rightOrthogonal I)
      (CochainComplex.IsKInjective.rightOrthogonal J)
  refine ⟨Triangle.mk g k δ, hT, hα I hI, hα J hJ, hα Z hZ,
    ⟨Arrow.isoMk eI eJ ?_⟩⟩
  simp [hg]

end DCAG.DerivedFunctor

end
