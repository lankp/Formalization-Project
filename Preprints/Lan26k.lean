/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.CategoryTheory.Triangulated.OrthogonalDecomposition.Defs

/-!
# The numbered results of [Lan26k]

Each numbered result of [Lan26k] whose tagged declaration needs Mathlib alone, stated against the
vocabulary of the module
`FourierMukai.ForMathlib.CategoryTheory.Triangulated.OrthogonalDecomposition.Defs` and proved by
`sorry`: the challenge of Lake's comparator `comparator/Lan26k.json`, whose solution is
`FourierMukaiTest/Comparator/Lan26k.lean`.  The results whose proofs need AxiomMath's algebraic
spaces are stated in `Preprints/Spaces/Lan26k.lean`.  A theorem is named after the label of its
result.  The results not stated are listed, with the reason, in `Preprints/Lan26k.todo`.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*.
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

/-- **Lemma 6.7** (`lem:orthogonal_basic`), (1): the members of an orthogonal decomposition are
closed under direct summands.

Source statement: "Let $\mathcal{T} = \oplus_{i \in I} \mathcal{A}_i$ be an orthogonal
decomposition of a triangulated category. (1) Each $\mathcal{A}_i$ is closed under direct summands
in $\mathcal{T}$." -/
theorem lem_orthogonal_basic1 (h : IsOrthogonalDecomposition 𝒜) (i : ι) :
    (𝒜 i).IsStableUnderRetracts := by
  sorry

/-- **Lemma 6.7** (`lem:orthogonal_basic`), (2): two different members of an orthogonal
decomposition have only zero objects in common.

Source statement: "Let $\mathcal{T} = \oplus_{i \in I} \mathcal{A}_i$ be an orthogonal
decomposition of a triangulated category. [...] (2) If $i, i' \in I$ are distinct, then
$\mathcal{A}_i \cap \mathcal{A}_{i'}$ consists only of zero objects." -/
theorem lem_orthogonal_basic2 (h : IsOrthogonalDecomposition 𝒜) {i j : ι} (hij : i ≠ j) {X : C}
    (hi : 𝒜 i X) (hj : 𝒜 j X) : IsZero X := by
  sorry

/-- **Lemma 6.7** (`lem:orthogonal_basic`), (3), first part: the image of an orthogonal
decomposition under a triangulated equivalence.

Source statement: "Let $\mathcal{T} = \oplus_{i \in I} \mathcal{A}_i$ be an orthogonal
decomposition of a triangulated category. [...] (3) Let
$F\colon \mathcal{T} \to \mathcal{T}'$ be an exact equivalence. For each $i \in I$, denote by
$F(\mathcal{A}_i)$ the strictly full subcategory of $\mathcal{T}'$ consisting of objects isomorphic
to $F(A)$ for some $A \in \mathcal{A}_i$. Then $\mathcal{T}' = \oplus_{i \in I} F(\mathcal{A}_i)$ is
an orthogonal decomposition." -/
theorem lem_orthogonal_basic3_decomposition (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    [F.IsEquivalence] (h : IsOrthogonalDecomposition 𝒜) :
    IsOrthogonalDecomposition fun i ↦ (𝒜 i).map F := by
  sorry

/-- **Lemma 6.7** (`lem:orthogonal_basic`), (3), second part: the image of a triangulated
subcategory under a triangulated equivalence is indecomposable if and only if the subcategory is.

Source statement: "Let $\mathcal{T} = \oplus_{i \in I} \mathcal{A}_i$ be an orthogonal
decomposition of a triangulated category. [...] (3) Let
$F\colon \mathcal{T} \to \mathcal{T}'$ be an exact equivalence. For each $i \in I$, denote by
$F(\mathcal{A}_i)$ the strictly full subcategory of $\mathcal{T}'$ consisting of objects isomorphic
to $F(A)$ for some $A \in \mathcal{A}_i$. [...] Moreover, $F(\mathcal{A}_i)$ is indecomposable if,
and only if, $\mathcal{A}_i$ is indecomposable."

It holds for every triangulated subcategory $\mathcal{A}$, not only for the members of an orthogonal
decomposition, and for $F$ fully faithful. -/
theorem lem_orthogonal_basic3_indecomposability (P : ObjectProperty C) [P.IsTriangulated]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful] :
    IsIndecomposable (P.map F).FullSubcategory ↔ IsIndecomposable P.FullSubcategory := by
  sorry

/-- **Lemma 6.8** (`lem:orthogonal_unique`): the uniqueness of the orthogonal decomposition with
indecomposable members.

Source statement: "Let $\mathcal{T}$ be a triangulated category. Suppose that
$\mathcal{T} = \oplus_{i \in I} \mathcal{A}_i$ and $\mathcal{T} = \oplus_{j \in J} \mathcal{B}_j$
are orthogonal decompositions. Assume that every $\mathcal{A}_i$ and every $\mathcal{B}_j$ is
indecomposable. Then there exists a unique bijection $\sigma\colon I \to J$ where
$\mathcal{A}_i = \mathcal{B}_{\sigma(i)}$ for every $i \in I$."

That the members are triangulated subcategories is part of an orthogonal decomposition; it is
assumed separately so that the members are triangulated categories in the statement. -/
theorem lem_orthogonal_unique (hA : IsOrthogonalDecomposition 𝒜) (hB : IsOrthogonalDecomposition ℬ)
    [∀ i, (𝒜 i).IsTriangulated] [∀ j, (ℬ j).IsTriangulated]
    [∀ i, IsIndecomposable (𝒜 i).FullSubcategory] [∀ j, IsIndecomposable (ℬ j).FullSubcategory] :
    ∃! σ : ι ≃ κ, ∀ i, 𝒜 i = ℬ (σ i) := by
  sorry

end

end Lan26k
