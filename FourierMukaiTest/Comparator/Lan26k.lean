/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.CategoryTheory.Triangulated.OrthogonalDecomposition.Defs
import FourierMukai.ForMathlib.CategoryTheory.Triangulated.OrthogonalDecomposition.Basic

/-!
# The solution of the comparator for [Lan26k]

Each statement of `Preprints/Lan26k.lean`, proved by one application of the library's tagged
theorem: the solution module of `comparator/Lan26k.json`.
-/

namespace Lan26k

section

open CategoryTheory CategoryTheory.ObjectProperty CategoryTheory.Pretriangulated Limits

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {ι : Type w} [Finite ι] {κ : Type w'} [Finite κ] {𝒜 : ι → ObjectProperty C}
  {ℬ : κ → ObjectProperty C}

/-- **Lemma 6.7**, by
`CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.isStableUnderRetracts`. -/
theorem lem_orthogonal_basic1 (h : IsOrthogonalDecomposition 𝒜) (i : ι) :
    (𝒜 i).IsStableUnderRetracts :=
  h.isStableUnderRetracts i

/-- **Lemma 6.7**, by
`CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.isZero`. -/
theorem lem_orthogonal_basic2 (h : IsOrthogonalDecomposition 𝒜) {i j : ι} (hij : i ≠ j) {X : C}
    (hi : 𝒜 i X) (hj : 𝒜 j X) : IsZero X :=
  h.isZero hij hi hj

/-- **Lemma 6.7**, by
`CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.map`. -/
theorem lem_orthogonal_basic3_decomposition (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [F.IsEquivalence] (h : IsOrthogonalDecomposition 𝒜) :
    IsOrthogonalDecomposition fun i ↦ (𝒜 i).map F :=
  h.map F

/-- **Lemma 6.7**, by
`CategoryTheory.ObjectProperty.isIndecomposable_map_iff`. -/
theorem lem_orthogonal_basic3_indecomposability (P : ObjectProperty C) [P.IsTriangulated]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful] :
    IsIndecomposable (P.map F).FullSubcategory ↔ IsIndecomposable P.FullSubcategory :=
  isIndecomposable_map_iff P F

/-- **Lemma 6.8**, by
`CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.existsUnique_equiv`. -/
theorem lem_orthogonal_unique (hA : IsOrthogonalDecomposition 𝒜) (hB : IsOrthogonalDecomposition ℬ)
    [∀ i, (𝒜 i).IsTriangulated] [∀ j, (ℬ j).IsTriangulated]
    [∀ i, IsIndecomposable (𝒜 i).FullSubcategory] [∀ j, IsIndecomposable (ℬ j).FullSubcategory] :
    ∃! σ : ι ≃ κ, ∀ i, 𝒜 i = ℬ (σ i) :=
  hA.existsUnique_equiv hB

end

end Lan26k
