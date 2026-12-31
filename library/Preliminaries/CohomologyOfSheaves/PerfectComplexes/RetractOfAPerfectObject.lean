/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/RetractOfAPerfectObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory
public import Preliminaries.DerivedCategories.Functor

/-!
# A retract of a perfect object is perfect

## Main results

* `CategoryTheory.Pretriangulated.exists_iso_biprod_of_retraction`: a retract in a pretriangulated
  category is a direct summand.
* `DCAG.Cohomology.PerfectDirectSummands.isPerfect_Q_obj_of_isStrictlyPerfect`: a strictly perfect
  complex represents a perfect object.
* `DCAG.Cohomology.PerfectDirectSummands.isPerfect_of_retract`: a retract of a perfect object of
  `D(O_X)` is perfect.

## References

* [Stacks Project, Tag 08CS](https://stacks.math.columbia.edu/tag/08CS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace StrictlyPerfect

universe v u

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- If `i : A ⟶ M` has a retraction in a pretriangulated category, then `M ≅ A ⊞ Z` for some `Z`,
and `i` corresponds to the inclusion of the first summand. -/
theorem exists_iso_biprod_of_retraction {A M : C} (i : A ⟶ M) (r : M ⟶ A) (hir : i ≫ r = 𝟙 A) :
    ∃ (Z : C) (e : M ≅ A ⊞ Z), i ≫ e.hom = biprod.inl := by
  obtain ⟨Z, p, d, hT⟩ := distinguished_cocone_triangle i
  have hmono : Mono i :=
    ⟨fun {_} g h hgh ↦ by
      rw [← Category.comp_id g, ← hir, ← Category.assoc, hgh, Category.assoc, hir,
        Category.comp_id]⟩
  obtain ⟨e, he, -⟩ := exists_iso_binaryBiproduct_of_distTriang (Triangle.mk i p d) hT
    (Triangle.mor₃_eq_zero_of_mono₁ (Triangle.mk i p d) hT hmono)
  exact ⟨Z, e, he⟩

end CategoryTheory.Pretriangulated

namespace DCAG.Cohomology.PerfectDirectSummands

universe d d'

variable {X : RingedSpace.{u, u}}

/-- A strictly perfect complex represents a perfect object of the derived category. -/
theorem isPerfect_Q_obj_of_isStrictlyPerfect [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    (P : CochainComplex (OXMod.{u, u} X) ℤ) (hP : IsStrictlyPerfect P) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (DerivedCategory.Q.obj P) :=
  ⟨P, ⟨PUnit.{u + 1}, fun _ ↦ ⊤, by simp, fun _ ↦
    ⟨RingedSpace.restrictComplex P ⊤,
      AlgebraicGeometry.RingedSpace.isStrictlyPerfect_restrictComplex hP ⊤, 𝟙 _, inferInstance⟩⟩,
    ⟨Iso.refl _⟩⟩

/-- If `i : M ⟶ K` has a retraction and `K` is a perfect object of `D(O_X)`, then `M` is perfect. -/
theorem isPerfect_of_retract [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    [∀ V : Opens X.carrier, HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict V.isOpenEmbedding))]
    {M K : DerivedCategory (OXMod.{u, u} X)} (i : M ⟶ K) (r : K ⟶ M) (hir : i ≫ r = 𝟙 M)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect K) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect M := by
  obtain ⟨Z, e, -⟩ := exists_iso_biprod_of_retraction i r hir
  exact (DCAG.Cohomology.TorAmplitude.isPerfect_of_biprod M Z
    (ObjectProperty.prop_of_iso
      (fun L : DerivedCategory (OXMod.{u, u} X) ↦
        DCAG.Cohomology.PerfectComplexes.IsPerfect L) e hK)).1

end DCAG.Cohomology.PerfectDirectSummands

end
