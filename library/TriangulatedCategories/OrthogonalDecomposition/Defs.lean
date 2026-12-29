/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Preliminaries.Tags.Attribute

/-!
# Orthogonal decompositions of triangulated categories: definitions

An orthogonal decomposition of a triangulated category is a finite family of triangulated
subcategories, closed under isomorphisms, with no nonzero morphisms between two different ones, such
that every object is a direct sum of objects of the members.  A triangulated category is
indecomposable if it is not zero and exactly one member of every orthogonal decomposition is not
zero.

## Main definitions

* `CategoryTheory.ObjectProperty.IsOrthogonalDecomposition`: orthogonal decompositions.
* `CategoryTheory.Pretriangulated.IsIndecomposable`: indecomposable triangulated categories.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Definition 6.6.

## Tags

triangulated category, orthogonal decomposition, indecomposable
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Definition 6.6** (`def:orthogonal_decomposition`), first part: orthogonal decompositions.

Source statement: "Let $\mathcal{T}$ be a triangulated category. An orthogonal decomposition of
$\mathcal{T}$ is a finite collection $\{\mathcal{A}_i\}_{i\in I}$ of strictly full triangulated
subcategories of $\mathcal{T}$ satisfying the following conditions: (1) If $i, i' \in I$ are
distinct, $A \in \mathcal{A}_i$, and $A' \in \mathcal{A}_{i'}$, then
$\operatorname{Hom}_{\mathcal{T}}(A, A') = 0$. (2) If $E \in \mathcal{T}$, then there exists
$A_i \in \mathcal{A}_i$ such that $E \cong \oplus_{i \in I} A_i$. We allow
$I = \varnothing$, so that the zero category admits the empty orthogonal decomposition."

A strictly full subcategory is given by the property of objects that defines it.  The condition (1)
says that $\mathcal{A}_i$ is contained in the left orthogonal of $\mathcal{A}_{i'}$. -/
@[paper Lan26k "def:orthogonal_decomposition" "(orthogonal decompositions)"]
structure ObjectProperty.IsOrthogonalDecomposition {ι : Type w} [Finite ι]
    (𝒜 : ι → ObjectProperty C) : Prop where
  /-- The members are closed under isomorphisms. -/
  isClosedUnderIsomorphisms (i : ι) : (𝒜 i).IsClosedUnderIsomorphisms
  /-- The members are triangulated subcategories. -/
  isTriangulated (i : ι) : (𝒜 i).IsTriangulated
  /-- There are no nonzero morphisms between objects of two different members. -/
  le_leftOrthogonal : Pairwise fun i j ↦ 𝒜 i ≤ (𝒜 j).leftOrthogonal
  /-- Every object is a direct sum of objects of the members. -/
  exists_iso_biproduct (X : C) : ∃ Y : ι → C, (∀ i, 𝒜 i (Y i)) ∧ Nonempty (X ≅ ⨁ Y)

variable (C) in
/-- **Definition 6.6** (`def:orthogonal_decomposition`), second part: indecomposable triangulated
categories.

Source statement: "Let $\mathcal{T}$ be a triangulated category. [...] We say that $\mathcal{T}$ is
indecomposable if it has a nonzero object and for every orthogonal decomposition $\mathcal{T} =
\oplus_{i \in I} \mathcal{A}_i$, there exists only one $\mathcal{A}_i$ with a nonzero object."

The index sets are finite types in the lowest universe; the statement for every finite index set is
`CategoryTheory.Pretriangulated.IsIndecomposable.existsUnique`. -/
@[paper Lan26k "def:orthogonal_decomposition" "(indecomposable)"]
class Pretriangulated.IsIndecomposable : Prop where
  /-- There is a nonzero object. -/
  exists_not_isZero : ∃ X : C, ¬ IsZero X
  /-- Exactly one member of an orthogonal decomposition has a nonzero object. -/
  existsUnique_of_isOrthogonalDecomposition {ι : Type} [Finite ι] {𝒜 : ι → ObjectProperty C}
    (h : ObjectProperty.IsOrthogonalDecomposition 𝒜) : ∃! i, ∃ X, 𝒜 i X ∧ ¬ IsZero X

end CategoryTheory
