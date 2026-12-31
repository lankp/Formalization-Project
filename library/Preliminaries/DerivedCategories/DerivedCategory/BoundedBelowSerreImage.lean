/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/BoundedBelowSerreImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle

/-!
# Exact functors into `D⁺_B`

Let `R : D(A) ⥤ D(A')` be an exact functor between derived categories of abelian categories which
preserves the objects in degrees `≥ m`, and let `B'` be a weak Serre subcategory of `A'`.

## Main results

* `DerivedCategoryB.derivedCategoryBPlus_map_obj_of_isGE`: for a bounded below object `K`, if
  `R(H^q(K)[0])` lies in `D⁺_{B'}(A')` for all `q`, then so does `R(K)`.
* `DerivedCategoryB.isTriangulated_derivedCategoryB`,
  `DerivedCategoryB.isTriangulated_derivedCategoryBBounded`: `D_B(A)` and `Dᵇ_B(A)` are triangulated
  subcategories.
* `DerivedCategoryB.derivedCategoryBBounded_eq_bounded_inf`: `Dᵇ_B(A)` consists of the bounded
  objects of `D_B(A)`.

## References

* [Stacks Project, Tag 06UQ](https://stacks.math.columbia.edu/tag/06UQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u v' u'

namespace DerivedCategoryB

open DerivedCategory ObjectProperty WeakSerre

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory A]

/-- An object of a weak Serre subcategory, placed in degree zero, lies in `D⁺_B(A)`. -/
theorem derivedCategoryBPlus_singleFunctor_obj (B : ObjectProperty A) (hB : IsWeakSerre B)
    (M : A) (hM : B M) :
    derivedCategoryBPlus B ((singleFunctor A 0).obj M) :=
  ⟨⟨0, fun n hn ↦ isZero_of_isGE _ 0 n hn⟩, derivedCategoryB_singleFunctor_obj B hB 0 hM⟩

section

variable {A' : Type u'} [Category.{v'} A'] [Abelian A'] [HasDerivedCategory A']
  (R : DerivedCategory A ⥤ DerivedCategory A') (B' : ObjectProperty A') (hB' : IsWeakSerre B')

include hB'

/-- The class of the objects `K` with `R(K)` in `D⁺_{B'}(A')` is closed under isomorphisms. -/
private theorem derivedCategoryBPlus_inverseImage_isClosedUnderIsomorphisms :
    ((derivedCategoryBPlus B').inverseImage R).IsClosedUnderIsomorphisms := by
  have := derivedCategoryBPlus_isClosedUnderIsomorphisms B' hB'
  infer_instance

/-- The class of the objects `K` with `R(K)` in `D⁺_{B'}(A')` is stable under the shift. -/
private theorem derivedCategoryBPlus_inverseImage_isStableUnderShift [R.CommShift ℤ] :
    ((derivedCategoryBPlus B').inverseImage R).IsStableUnderShift ℤ := by
  have := derivedCategoryBPlus_isStableUnderShift B' hB'
  refine ⟨fun a ↦ ⟨fun K hK ↦ ?_⟩⟩
  exact (derivedCategoryBPlus_isClosedUnderIsomorphisms B' hB').of_iso
    ((R.commShiftIso a).app K).symm ((derivedCategoryBPlus B').le_shift a _ hK)

/-- If `R` is exact, the class of the objects `K` with `R(K)` in `D⁺_{B'}(A')` contains the second
object of a distinguished triangle if it contains the first and the third. -/
private theorem derivedCategoryBPlus_inverseImage_isTriangulatedClosed₂ [R.CommShift ℤ]
    [R.IsTriangulated] :
    ((derivedCategoryBPlus B').inverseImage R).IsTriangulatedClosed₂ := by
  have := derivedCategoryBPlus_isClosedUnderIsomorphisms B' hB'
  have := derivedCategoryBPlus_isTriangulated B' hB'
  have := derivedCategoryBPlus_inverseImage_isClosedUnderIsomorphisms R B' hB'
  refine IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ ↦ ?_)
  exact (derivedCategoryBPlus B').ext_of_isTriangulatedClosed₂ (R.mapTriangle.obj T)
    (R.map_distinguished T hT) h₁ h₃

/-- If `K` lies in degrees `≥ a` and `R(H^p(K)[0])` lies in `D⁺_{B'}(A')` for all `p`, then so does
`R(τ^{< c} K)`. -/
private theorem derivedCategoryBPlus_map_truncLT_obj [R.CommShift ℤ] [R.IsTriangulated]
    (K : DerivedCategory A) (a c : ℤ) (hac : a < c) [K.IsGE a]
    (hH : ∀ q : ℤ, derivedCategoryBPlus B'
      (R.obj ((singleFunctor A 0).obj ((homologyFunctor A q).obj K)))) :
    derivedCategoryBPlus B' (R.obj ((TStructure.t.truncLT c).obj K)) := by
  have := derivedCategoryBPlus_inverseImage_isClosedUnderIsomorphisms R B' hB'
  have := derivedCategoryBPlus_inverseImage_isStableUnderShift R B' hB'
  have := derivedCategoryBPlus_inverseImage_isTriangulatedClosed₂ R B' hB'
  refine ((derivedCategoryBPlus B').inverseImage R).prop_of_isGE_of_isLE a (c - 1 - a).toNat _
    inferInstance (TStructure.t.isLE_truncLT_obj K c _ (by lia)) fun p hp₁ hp₂ ↦ ?_
  have := isIso_homologyMap_truncLTι_app c p (by lia) K
  exact ((derivedCategoryBPlus B').inverseImage R).prop_of_iso ((singleFunctor A 0).mapIso
    (asIso ((homologyFunctor A p).map ((TStructure.t.truncLTι c).app K)))).symm (hH p)

/-- Let `R` be an exact functor that carries `D^{≥ m}(A)` into `D^{≥ m}(A')` for all `m`, and `K` an
object in degrees `≥ a`. If `R(H^q(K)[0])` lies in `D⁺_{B'}(A')` for all `q`, then so does `R(K)`.
-/
theorem derivedCategoryBPlus_map_obj_of_isGE [R.CommShift ℤ] [R.IsTriangulated]
    (hR : ∀ (L : DerivedCategory A) (m : ℤ), L.IsGE m → (R.obj L).IsGE m)
    (K : DerivedCategory A) (a : ℤ) (hGE : K.IsGE a)
    (hH : ∀ q : ℤ, derivedCategoryBPlus B'
      (R.obj ((singleFunctor A 0).obj ((homologyFunctor A q).obj K)))) :
    derivedCategoryBPlus B' (R.obj K) := by
  have hRK : (R.obj K).IsGE a := hR K a hGE
  refine ⟨⟨a, fun i hi ↦ isZero_of_isGE (R.obj K) a i hi⟩, fun q ↦ ?_⟩
  by_cases haq : a ≤ q
  · have hiso : IsIso ((homologyFunctor A' q).map
        (R.map ((TStructure.t.truncLTι (q + 1)).app K))) :=
      isIso_homologyMap_mor₁_of_isGE₃ (R.mapTriangle.obj _)
        (R.map_distinguished _ (TStructure.t.triangleLTGE_distinguished (q + 1) K)) q (q + 1)
        (hR ((TStructure.t.truncGE (q + 1)).obj K) (q + 1) inferInstance) (by lia)
    exact hB'.isClosedUnderIsomorphisms.of_iso
      (asIso ((homologyFunctor A' q).map (R.map ((TStructure.t.truncLTι (q + 1)).app K))))
      ((derivedCategoryBPlus_map_truncLT_obj R B' hB' K a (q + 1) (by lia) hH).2 q)
  · exact zero_mem_of_isWeakSerre B' hB' _ (isZero_of_isGE (R.obj K) a q (by lia))

end

/-- `D_B(A)` is a triangulated subcategory of `D(A)`. -/
instance isTriangulated_derivedCategoryB {A : Type*} [Category A] [Abelian A]
    [HasDerivedCategory A] (B : ObjectProperty A) [B.IsWeakSerreClass] :
    (derivedCategoryB B).IsTriangulated :=
  derivedCategoryB_isTriangulated B (WeakSerre.isWeakSerre_of_isWeakSerreClass B)

/-- `Dᵇ_B(A)` is a triangulated subcategory of `D(A)`. -/
instance isTriangulated_derivedCategoryBBounded {A : Type*} [Category A] [Abelian A]
    [HasDerivedCategory A] (B : ObjectProperty A) [B.IsWeakSerreClass] :
    (derivedCategoryBBounded B).IsTriangulated :=
  derivedCategoryBBounded_isTriangulated B (WeakSerre.isWeakSerre_of_isWeakSerreClass B)

/-- `Dᵇ_B(A)` is the intersection of `D_B(A)` and the bounded objects of the canonical
t-structure. -/
theorem derivedCategoryBBounded_eq_bounded_inf {A : Type*} [Category A] [Abelian A]
    [HasDerivedCategory A] (B : ObjectProperty A) :
    derivedCategoryBBounded B =
      (DerivedCategory.TStructure.t (C := A)).bounded ⊓
        fun K ↦ ∀ n : ℤ, B ((DerivedCategory.homologyFunctor A n).obj K) := by
  funext K
  exact propext (and_congr_left fun _ ↦ and_congr (isBoundedBelow_iff_exists_isGE K)
    (isBoundedAbove_iff_exists_isLE K))

end DerivedCategoryB

end
