/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Devissage/NatTransOnDerivedModulesByShifts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.KFlat.FilteredColimitShifts
import Preliminaries.MoreOnAlgebra.Devissage.IsoLocusOfNatTrans

/-!
# Transformations of exact functors on the derived category of a ring

Let `R` be a ring and `α : F ⟶ G` a transformation of exact functors on `D(R)` that preserve direct
sums. If `α` is an isomorphism on all shifts of `R`, it is an isomorphism.

## Main results

* `DCAG.CategoryTheory.ComponentwiseInvertibility.isIso_app_of_shifts_of_regularModule`: the
  statement above.

## Implementation notes

The derived category is the standard one. The statement for compactly generated categories,
`DCAG.CompactDevissage.isIso_app_of_isCompactlyGenerated_of_forall_shift`, does not apply: it asks
for direct sums indexed by the types in the universe of the morphisms.

## References

* [Stacks Project, Tag 09PB](https://stacks.math.columbia.edu/tag/09PB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.CompactDevissage

universe u v

namespace DCAG.CategoryTheory.ComponentwiseInvertibility

attribute [local instance] HasDerivedCategory.standard

variable {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {R : Type u} [Ring R] [Small.{v} R]

/-- Let `α : F ⟶ G` be a transformation of exact functors on `D(R)` that preserve direct sums. If
`α` is an isomorphism on all shifts of `R`, it is an isomorphism on every object. The transformation
need not commute with the shift. -/
theorem isIso_app_of_shifts_of_regularModule
    {F G : DerivedCategory (ModuleCat.{v} R) ⥤ D}
    [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    [∀ I : Type v, PreservesColimitsOfShape (Discrete I) F]
    [∀ I : Type v, PreservesColimitsOfShape (Discrete I) G]
    (α : F ⟶ G)
    (h : ∀ n : ℤ, IsIso (α.app
      (((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj
        (ModuleCat.of R (Shrink.{v} R)))⟦n⟧)))
    (K : DerivedCategory (ModuleCat.{v} R)) : IsIso (α.app K) := by
  have all (L : DerivedCategory (ModuleCat.{v} R)) : isoLocus α L := by
    refine (CochainComplex.KFlat.property_of_coproducts_of_two_out_of_three_of_shifts
      (R := R)).2 (isoLocus α) ?_ ?_ ?_ L
    · intro I M _ hM
      exact isoLocus_of_isColimit α _ (colimit.isColimit (Discrete.functor M)) fun i ↦ hM i.as
    · intro T hT
      exact ⟨isoLocus_obj₃ α T hT, isIso_app_middle_of_all_shifts F G α T hT, fun h₂ h₃ ↦
        isIso_app_middle_of_all_shifts F G α T.invRotate (inv_rot_of_distTriang T hT)
          (isoLocus_shift α h₃ (-1)) h₂⟩
    · exact fun n ↦ isoLocus_shift α h n
  exact (α.isIso_app_iff_of_iso
    ((shiftFunctorZero (DerivedCategory (ModuleCat.{v} R)) ℤ).app K)).1 (all K 0)

end DCAG.CategoryTheory.ComponentwiseInvertibility
