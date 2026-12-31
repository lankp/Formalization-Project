/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedSerreInducedTStructure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle

/-!
# The t-structure on `Dᵇ_B(A)`

Let `B` be a weak Serre subcategory of an abelian category `A`.  The truncation functors of the
canonical t-structure of `D(A)` preserve `D_B(A)` and `Dᵇ_B(A)`, so that `Dᵇ_B(A)` has the induced
t-structure.

## Main results

* `DerivedCategoryB.derivedCategoryB_truncLT_obj`, `DerivedCategoryB.derivedCategoryB_truncGE_obj`:
  the truncations preserve `D_B(A)`.
* `DerivedCategoryB.isBounded_truncLT_obj`, `DerivedCategoryB.isBounded_truncGE_obj`: they preserve
  bounded objects.
* `DerivedCategoryB.hasInducedTStructure_derivedCategoryBBounded`: the canonical t-structure of
  `D(A)` induces one on `Dᵇ_B(A)`.

## References

* [Stacks Project, Tag 06UQ](https://stacks.math.columbia.edu/tag/06UQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategoryB

open DerivedCategory ObjectProperty WeakSerre

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- `τ^{<c}K` lies in `D_B(A)` if `K` does. -/
theorem derivedCategoryB_truncLT_obj (B : ObjectProperty A) (hB : IsWeakSerre B) (c : ℤ)
    (K : DerivedCategory A) (hK : derivedCategoryB B K) :
    derivedCategoryB B ((TStructure.t.truncLT c).obj K) := by
  intro i
  by_cases hi : i < c
  · exact hB.isClosedUnderIsomorphisms.of_iso
      ((truncLTCompHomologyFunctorIso c i hi).app K).symm (hK i)
  · exact zero_mem_of_isWeakSerre B hB _
      (isZero_of_isLE ((TStructure.t.truncLT c).obj K) (c - 1) i (by lia))

/-- `τ^{≥c}K` lies in `D_B(A)` if `K` does. -/
theorem derivedCategoryB_truncGE_obj (B : ObjectProperty A) (hB : IsWeakSerre B) (c : ℤ)
    (K : DerivedCategory A) (hK : derivedCategoryB B K) :
    derivedCategoryB B ((TStructure.t.truncGE c).obj K) := by
  intro i
  by_cases hi : c ≤ i
  · exact hB.isClosedUnderIsomorphisms.of_iso
      ((truncGECompHomologyFunctorIso c i hi).app K) (hK i)
  · exact zero_mem_of_isWeakSerre B hB _
      (isZero_of_isGE ((TStructure.t.truncGE c).obj K) c i (by lia))

/-- `τ^{<c}K` is cohomologically bounded if `K` is. -/
theorem isBounded_truncLT_obj (c : ℤ) (K : DerivedCategory A) (hK : IsBounded K) :
    IsBounded ((TStructure.t.truncLT c).obj K) := by
  obtain ⟨n₀, hn₀⟩ := hK.1
  refine ⟨⟨n₀, fun i hi ↦ ?_⟩, ⟨c - 1, fun i hi ↦ ?_⟩⟩
  · by_cases hic : i < c
    · exact (hn₀ i hi).of_iso ((truncLTCompHomologyFunctorIso c i hic).app K)
    · exact isZero_of_isLE ((TStructure.t.truncLT c).obj K) (c - 1) i (by lia)
  · exact isZero_of_isLE ((TStructure.t.truncLT c).obj K) (c - 1) i hi

/-- `τ^{≥c}K` is cohomologically bounded if `K` is. -/
theorem isBounded_truncGE_obj (c : ℤ) (K : DerivedCategory A) (hK : IsBounded K) :
    IsBounded ((TStructure.t.truncGE c).obj K) := by
  obtain ⟨n₀, hn₀⟩ := hK.2
  refine ⟨⟨c, fun i hi ↦ ?_⟩, ⟨n₀, fun i hi ↦ ?_⟩⟩
  · exact isZero_of_isGE ((TStructure.t.truncGE c).obj K) c i hi
  · by_cases hic : c ≤ i
    · exact (hn₀ i hi).of_iso ((truncGECompHomologyFunctorIso c i hic).app K).symm
    · exact isZero_of_isGE ((TStructure.t.truncGE c).obj K) c i (by lia)

/-- `τ^{<c}K` lies in `Dᵇ_B(A)` if `K` does. -/
theorem derivedCategoryBBounded_truncLT_obj (B : ObjectProperty A) (hB : IsWeakSerre B) (c : ℤ)
    (K : DerivedCategory A) (hK : derivedCategoryBBounded B K) :
    derivedCategoryBBounded B ((TStructure.t.truncLT c).obj K) :=
  ⟨isBounded_truncLT_obj c K hK.1, derivedCategoryB_truncLT_obj B hB c K hK.2⟩

/-- `τ^{≥c}K` lies in `Dᵇ_B(A)` if `K` does. -/
theorem derivedCategoryBBounded_truncGE_obj (B : ObjectProperty A) (hB : IsWeakSerre B) (c : ℤ)
    (K : DerivedCategory A) (hK : derivedCategoryBBounded B K) :
    derivedCategoryBBounded B ((TStructure.t.truncGE c).obj K) :=
  ⟨isBounded_truncGE_obj c K hK.1, derivedCategoryB_truncGE_obj B hB c K hK.2⟩

/-- The canonical t-structure of `D(A)` induces one on `Dᵇ_B(A)`. -/
instance hasInducedTStructure_derivedCategoryBBounded (B : ObjectProperty A)
    [B.IsWeakSerreClass] :
    (derivedCategoryBBounded B).HasInducedTStructure (DerivedCategory.TStructure.t (C := A)) :=
  have hB : IsWeakSerre B := isWeakSerre_of_isWeakSerreClass B
  HasInducedTStructure.mk' fun K hK n ↦
    ⟨derivedCategoryBBounded_truncLT_obj B hB (n + 1) K hK,
      derivedCategoryBBounded_truncGE_obj B hB n K hK⟩

end DerivedCategoryB

end
