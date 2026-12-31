/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/Triangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Triangulated.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus
import Preliminaries.Tags.StacksAttribute

/-!
# Triangulated subcategories of the homotopy category

Let `A` be an additive category and `K(A)` the homotopy category of `ℤ`-indexed cochain complexes. A
property of complexes that passes to shifts and mapping cones defines a full triangulated
subcategory of `K(A)`; examples are the categories `K⁻(A)` and `Kᵇ(A)` of bounded above and of
bounded complexes.

## Main results

* `HomotopyCategory.isTriangulated_strictMap_quotient`: the criterion.
* `HomotopyCategory.isTriangulated_minus_bounded`: `K⁻(A)` and `Kᵇ(A)` are triangulated
  subcategories.

## References

* [Stacks Project, Tag 013H](https://stacks.math.columbia.edu/tag/013H)
* [Stacks Project, Tag 014Q](https://stacks.math.columbia.edu/tag/014Q)
* [Stacks Project, Tag 05RQ](https://stacks.math.columbia.edu/tag/05RQ)
-/

@[expose] public section

add_to_stacks 014Q "the distinguished triangles of the homotopy category"
  HomotopyCategory.Pretriangulated.distinguishedTriangles
add_to_stacks 014Q "distinguished triangles are those of termwise split exact sequences"
  HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit
add_to_stacks 014Q "the triangle associated to a termwise split exact sequence"
  CochainComplex.trianglehOfDegreewiseSplit
add_to_sga "4½ Etat_0 1.2.2" HomotopyCategory.Pretriangulated.distinguishedTriangles
add_to_sga "4 XVII 1.1.1" HomotopyCategory.Pretriangulated.distinguishedTriangles
add_to_sga "4½ Etat_0 1.2.4" HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit
add_to_stacks 013H "(1) Comp(A), the category of cochain complexes" CochainComplex
add_to_stacks 013H "(2) bounded below complexes" CochainComplex.plus
add_to_stacks 013H "(5) Comp⁺(A), the full subcategory of bounded below complexes"
  CochainComplex.Plus
add_to_stacks 013H "(6) K(A), with homotopy classes of maps as morphisms (at `ComplexShape.up ℤ`)"
  HomotopyCategory
add_to_stacks 013H "(7) K⁺(A), as a property of objects of K(A)" HomotopyCategory.plus
add_to_stacks 013H "(7) K⁺(A)" HomotopyCategory.Plus

open CategoryTheory Limits ZeroObject Pretriangulated

/-- An additive category has binary biproducts. -/
instance {A : Type*} [Category* A] [Preadditive A] [HasFiniteBiproducts A] :
    HasBinaryBiproducts A :=
  hasBinaryBiproducts_of_finite_biproducts A

namespace HomotopyCategory

variable {C : Type*} [Category* C] [Preadditive C]

/-- The image in the homotopy category of a complex `K` has the strict image of a property `P` of
complexes if and only if `K` has `P`. -/
lemma strictMap_quotient_obj_iff {ι : Type*} {c : ComplexShape ι}
    (P : ObjectProperty (HomologicalComplex C c)) (K : HomologicalComplex C c) :
    P.strictMap (quotient C c) ((quotient C c).obj K) ↔ P K := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨_, h⟩⟩
  obtain ⟨L, hP, hL⟩ := (ObjectProperty.strictMap_iff ..).1 h
  obtain rfl : L = K := congr_arg Quotient.as hL
  exact hP

variable [HasZeroObject C] [HasBinaryBiproducts C]

/-- The strict image in the homotopy category of a property of cochain complexes that passes to
mapping cones is closed under the third object of distinguished triangles. -/
lemma isTriangulatedClosed₃_strictMap_quotient (P : ObjectProperty (CochainComplex C ℤ))
    (hP : ∀ ⦃K L : CochainComplex C ℤ⦄ (f : K ⟶ L),
      P K → P L → P (CochainComplex.mappingCone f)) :
    (P.strictMap (quotient C (.up ℤ))).IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    obtain ⟨X₁, X₂, X₃, mor₁, mor₂, mor₃⟩ := T
    obtain ⟨K, rfl⟩ := X₁.quotient_obj_surjective
    obtain ⟨L, rfl⟩ := X₂.quotient_obj_surjective
    obtain ⟨f, rfl⟩ := (quotient _ _).map_surjective mor₁
    let e := isoTriangleOfIso₁₂ _ _ hT (mappingCone_triangleh_distinguished f) (Iso.refl _)
      (Iso.refl _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    exact ⟨_, ⟨_, hP f ((strictMap_quotient_obj_iff P K).1 h₁)
      ((strictMap_quotient_obj_iff P L).1 h₂)⟩, ⟨Triangle.π₃.mapIso e⟩⟩

/-- Let `P` be a property of cochain complexes that the zero complex has and that passes to shifts
and mapping cones. Then its strict image in the homotopy category is a triangulated
subcategory. -/
lemma isTriangulated_strictMap_quotient (P : ObjectProperty (CochainComplex C ℤ))
    (hzero : P 0) (hshift : ∀ (K : CochainComplex C ℤ) (n : ℤ), P K → P (K⟦n⟧))
    (hcone : ∀ {K L : CochainComplex C ℤ} (f : K ⟶ L), P K → P L →
      P (CochainComplex.mappingCone f)) :
    (P.strictMap (quotient C (ComplexShape.up ℤ))).IsTriangulated := by
  have : (P.strictMap (quotient C (ComplexShape.up ℤ))).ContainsZero :=
    ⟨⟨(quotient _ _).obj 0, Functor.map_isZero _ (isZero_zero _), ⟨_, hzero⟩⟩⟩
  have : (P.strictMap (quotient C (ComplexShape.up ℤ))).IsStableUnderShift ℤ :=
    ⟨fun n ↦ ⟨fun X hX ↦ by
      obtain ⟨K : CochainComplex _ _, rfl⟩ := X.quotient_obj_surjective
      rw [ObjectProperty.prop_shift_iff, shift_quotient_obj]
      exact ⟨_, hshift _ _ ((strictMap_quotient_obj_iff P K).1 hX)⟩⟩⟩
  have : (P.strictMap (quotient C (ComplexShape.up ℤ))).IsTriangulatedClosed₃ :=
    isTriangulatedClosed₃_strictMap_quotient P fun _ _ f ↦ hcone f
  exact { toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃ }

/-- The homotopy categories `K⁻(A)` of bounded above and `Kᵇ(A)` of bounded complexes in an additive
category `A` are full triangulated subcategories of `K(A)` ([Stacks, Tag 05RQ]). For `K⁺(A)` this is
Mathlib's instance for `HomotopyCategory.plus A`. -/
@[stacks 05RQ "K⁻(A), Kᵇ(A)", stacks 013H "(7) K⁻(A), Kᵇ(A)", sga "6 I 1.1.5",
  sga "4½ Etat_0 1.2.3"]
theorem isTriangulated_minus_bounded
    (A : Type*) [Category* A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A] :
    ((CochainComplex.minus A).strictMap (quotient A (ComplexShape.up ℤ))).IsTriangulated ∧
      ((CochainComplex.plus A ⊓ CochainComplex.minus A).strictMap
        (quotient A (ComplexShape.up ℤ))).IsTriangulated := by
  have hz : CochainComplex.minus A 0 := ⟨0, inferInstance⟩
  have hs (K : CochainComplex A ℤ) (n : ℤ) :
      CochainComplex.minus A K → CochainComplex.minus A (K⟦n⟧) := by
    rintro ⟨l, _⟩
    exact ⟨l - n, K.isStrictlyLE_shift l n _ (by lia)⟩
  have hc {K L : CochainComplex A ℤ} (f : K ⟶ L) : CochainComplex.minus A K →
      CochainComplex.minus A L → CochainComplex.minus A (CochainComplex.mappingCone f) := by
    rintro ⟨m₁, _⟩ ⟨m₂, _⟩
    exact ⟨max (m₁ - 1) m₂, CochainComplex.isStrictlyLE_mappingCone f m₁ m₂ _⟩
  refine ⟨isTriangulated_strictMap_quotient _ hz hs hc,
    isTriangulated_strictMap_quotient _ ⟨⟨0, inferInstance⟩, hz⟩ ?_ ?_⟩
  · rintro K n ⟨⟨k, _⟩, h⟩
    exact ⟨⟨k - n, K.isStrictlyGE_shift k n _ (by lia)⟩, hs K n h⟩
  · rintro K L f ⟨⟨n₁, _⟩, h₁⟩ ⟨⟨n₂, _⟩, h₂⟩
    exact ⟨⟨min (n₁ - 1) n₂, CochainComplex.isStrictlyGE_mappingCone f n₁ n₂ _⟩, hc f h₁ h₂⟩

end HomotopyCategory

end
