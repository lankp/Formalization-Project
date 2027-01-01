/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import TriangulatedCategories.OrthogonalDecomposition.Defs

/-!
# Orthogonal decompositions of triangulated categories

The members of an orthogonal decomposition of a triangulated category are closed under direct
summands, two different members meet in the zero objects, and a triangulated equivalence carries
orthogonal decompositions to orthogonal decompositions.  Two orthogonal decompositions with
indecomposable members agree up to a unique bijection of the index sets.

## Main results

* `CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.isStableUnderRetracts`,
  `CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.isZero`,
  `CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.map`,
  `CategoryTheory.ObjectProperty.isIndecomposable_map_iff`: the members of an orthogonal
  decomposition are closed under direct summands and meet in zero, and equivalences preserve
  decompositions and indecomposable members ([Lan26k, Lemma 6.7]).
* `CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.existsUnique_equiv`: an orthogonal
  decomposition with indecomposable members is unique ([Lan26k, Lemma 6.8]).

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Section 6.

## Tags

triangulated category, orthogonal decomposition, indecomposable
-/

public section

universe w w' v v' u u'

namespace CategoryTheory

open Limits
open scoped ZeroObject

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace ObjectProperty.IsOrthogonalDecomposition

variable {ι : Type w} [Finite ι] {𝒜 : ι → ObjectProperty C}

/-- The zero category has the empty orthogonal decomposition. -/
theorem of_isEmpty [IsEmpty ι] (hC : ∀ X : C, IsZero X) : IsOrthogonalDecomposition 𝒜 where
  isClosedUnderIsomorphisms := isEmptyElim
  isTriangulated := isEmptyElim
  le_leftOrthogonal := fun i ↦ isEmptyElim i
  exists_iso_biproduct X := ⟨isEmptyElim, isEmptyElim, ⟨(hC X).iso (hC _)⟩⟩

/-- A triangulated category is the orthogonal decomposition with the single member $\mathcal{T}$. -/
theorem of_unique [Unique ι] : IsOrthogonalDecomposition fun _ : ι ↦ (⊤ : ObjectProperty C) where
  isClosedUnderIsomorphisms _ := inferInstance
  isTriangulated _ :=
    { exists_zero := ⟨0, isZero_zero C, trivial⟩
      isStableUnderShiftBy _ := ⟨fun _ _ ↦ trivial⟩
      ext₂' _ _ _ _ := ⟨_, trivial, ⟨Iso.refl _⟩⟩ }
  le_leftOrthogonal i j hij := (hij (Subsingleton.elim i j)).elim
  exists_iso_biproduct X := ⟨fun _ ↦ X, fun _ ↦ trivial, ⟨(biproductUniqueIso fun _ : ι ↦ X).symm⟩⟩

/-- An orthogonal decomposition, with another index set. -/
theorem comp_equiv {κ : Type w'} [Finite κ] (h : IsOrthogonalDecomposition 𝒜) (e : κ ≃ ι) :
    IsOrthogonalDecomposition (𝒜 ∘ e) where
  isClosedUnderIsomorphisms i := h.isClosedUnderIsomorphisms (e i)
  isTriangulated i := h.isTriangulated (e i)
  le_leftOrthogonal _ _ hij := h.le_leftOrthogonal (e.injective.ne hij)
  exists_iso_biproduct X := by
    obtain ⟨Y, hY, ⟨f⟩⟩ := h.exists_iso_biproduct X
    exact ⟨Y ∘ e, fun i ↦ hY (e i),
      ⟨f ≪≫ (biproduct.whiskerEquiv e fun i ↦ Iso.refl (Y (e i))).symm⟩⟩

/-- **Lemma 6.7** (`lem:orthogonal_basic`), (2): two different members of an orthogonal
decomposition have only zero objects in common.

Source statement: "Let $\mathcal{T} = \oplus_{i \in I} \mathcal{A}_i$ be an orthogonal
decomposition of a triangulated category. [...] (2) If $i, i' \in I$ are distinct, then
$\mathcal{A}_i \cap \mathcal{A}_{i'}$ consists only of zero objects." -/
@[paper Lan26k "lem:orthogonal_basic" "(2)"]
theorem isZero (h : IsOrthogonalDecomposition 𝒜) {i j : ι} (hij : i ≠ j) {X : C} (hi : 𝒜 i X)
    (hj : 𝒜 j X) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (h.le_leftOrthogonal hij X hi (𝟙 X) hj)

/-- A direct summand in $\mathcal{A}_l$ of an object of $\mathcal{A}_i$ is zero, if $l \ne i$. -/
theorem isZero_of_retract (h : IsOrthogonalDecomposition 𝒜) {i l : ι} (hl : l ≠ i) {X Y : C}
    (r : Retract Y X) (hX : 𝒜 i X) (hY : 𝒜 l Y) : IsZero Y := by
  rw [IsZero.iff_id_eq_zero, ← r.retract, h.le_leftOrthogonal hl Y hY r.i hX, zero_comp]

/-- An object whose summands other than the `i`-th one are zero is in $\mathcal{A}_i$. -/
theorem prop_of_iso_biproduct (h : IsOrthogonalDecomposition 𝒜) {i : ι} {X : C} {Y : ι → C}
    (hY : 𝒜 i (Y i)) (e : X ≅ ⨁ Y) (h0 : ∀ l ≠ i, IsZero (Y l)) : 𝒜 i X := by
  have := h.isClosedUnderIsomorphisms i
  have hπ : IsIso (biproduct.π Y i) := by
    refine ⟨biproduct.ι Y i, ?_, biproduct.ι_π_self Y i⟩
    refine biproduct.hom_ext' _ _ fun l ↦ ?_
    obtain rfl | hl := eq_or_ne l i
    · simp
    · exact (h0 l hl).eq_of_src _ _
  exact (𝒜 i).prop_of_iso (e ≪≫ asIso (biproduct.π Y i)).symm hY

/-- **Lemma 6.7** (`lem:orthogonal_basic`), (1): the members of an orthogonal decomposition are
closed under direct summands.

Source statement: "Let $\mathcal{T} = \oplus_{i \in I} \mathcal{A}_i$ be an orthogonal
decomposition of a triangulated category. (1) Each $\mathcal{A}_i$ is closed under direct summands
in $\mathcal{T}$." -/
@[paper Lan26k "lem:orthogonal_basic" "(1)"]
theorem isStableUnderRetracts (h : IsOrthogonalDecomposition 𝒜) (i : ι) :
    (𝒜 i).IsStableUnderRetracts where
  of_retract {Y X} r hX := by
    obtain ⟨Z, hZ, ⟨e⟩⟩ := h.exists_iso_biproduct Y
    exact h.prop_of_iso_biproduct (hZ i) e fun l hl ↦ h.isZero_of_retract hl
      ((((biproduct.bicone Z).retract l).trans (Retract.ofIso e.symm)).trans r) hX (hZ l)

section Equivalence

variable (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence]

/-- **Lemma 6.7** (`lem:orthogonal_basic`), (3), first part: the image of an orthogonal
decomposition under a triangulated equivalence.

Source statement: "Let $\mathcal{T} = \oplus_{i \in I} \mathcal{A}_i$ be an orthogonal
decomposition of a triangulated category. [...] (3) Let
$F\colon \mathcal{T} \to \mathcal{T}'$ be an exact equivalence. For each $i \in I$, denote by
$F(\mathcal{A}_i)$ the strictly full subcategory of $\mathcal{T}'$ consisting of objects isomorphic
to $F(A)$ for some $A \in \mathcal{A}_i$. Then $\mathcal{T}' = \oplus_{i \in I} F(\mathcal{A}_i)$ is
an orthogonal decomposition." -/
@[paper Lan26k "lem:orthogonal_basic" "(3), decomposition"]
protected theorem map (h : IsOrthogonalDecomposition 𝒜) :
    IsOrthogonalDecomposition fun i ↦ (𝒜 i).map F where
  isClosedUnderIsomorphisms _ := inferInstance
  isTriangulated i := have := h.isTriangulated i; inferInstance
  le_leftOrthogonal := by
    rintro i j hij _ ⟨A, hA, ⟨e⟩⟩ _ f ⟨A', hA', ⟨e'⟩⟩
    obtain ⟨g, hg⟩ := F.map_surjective (e.hom ≫ f ≫ e'.inv)
    rw [h.le_leftOrthogonal hij A hA g hA', F.map_zero] at hg
    rw [← cancel_epi e.hom, ← cancel_mono e'.inv, Category.assoc, ← hg, comp_zero, zero_comp]
  exists_iso_biproduct Y := by
    have := preservesBiproductsOfShape_of_preservesCoproductsOfShape (J := ι) F
    obtain ⟨A, hA, ⟨e⟩⟩ := h.exists_iso_biproduct (F.objPreimage Y)
    exact ⟨fun i ↦ F.obj (A i), fun i ↦ (𝒜 i).prop_map_obj F (hA i),
      ⟨(F.objObjPreimageIso Y).symm ≪≫ F.mapIso e ≪≫ F.mapBiproduct A⟩⟩

end Equivalence

end ObjectProperty.IsOrthogonalDecomposition

namespace Pretriangulated.IsIndecomposable

open ObjectProperty

/-- Exactly one member of an orthogonal decomposition of an indecomposable triangulated category has
a nonzero object, for every finite index set. -/
theorem existsUnique [IsIndecomposable C] {ι : Type w} [Finite ι] {𝒜 : ι → ObjectProperty C}
    (h : IsOrthogonalDecomposition 𝒜) : ∃! i, ∃ X, 𝒜 i X ∧ ¬ IsZero X := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact (e.symm.existsUnique_congr fun _ ↦ Iff.rfl).1
    (existsUnique_of_isOrthogonalDecomposition (h.comp_equiv e.symm))

/-- A triangulated category that is equivalent to an indecomposable one is indecomposable. -/
theorem of_isEquivalence (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence]
    [IsIndecomposable D] : IsIndecomposable C where
  exists_not_isZero := by
    obtain ⟨Y, hY⟩ := exists_not_isZero (C := D)
    exact ⟨F.objPreimage Y, fun h ↦ hY ((F.map_isZero h).of_iso (F.objObjPreimageIso Y).symm)⟩
  existsUnique_of_isOrthogonalDecomposition {ι _ 𝒜} h := by
    refine (existsUnique_congr fun i ↦ ⟨?_, ?_⟩).1 (existsUnique (h.map F))
    · rintro ⟨_, ⟨A, hA, ⟨e⟩⟩, h0⟩
      exact ⟨A, hA, fun hA0 ↦ h0 ((F.map_isZero hA0).of_iso e.symm)⟩
    · rintro ⟨A, hA, h0⟩
      exact ⟨F.obj A, prop_map_obj _ F hA, fun h ↦ h0 (.of_full_of_faithful_of_isZero F A h)⟩

/-- Of two equivalent triangulated categories, one is indecomposable if and only if the other is. -/
theorem iff_of_isEquivalence (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence] :
    IsIndecomposable C ↔ IsIndecomposable D := by
  let adj : F ⊣ F.inv := F.asEquivalence.toAdjunction
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  exact ⟨fun _ ↦ of_isEquivalence F.inv, fun _ ↦ of_isEquivalence F⟩

end Pretriangulated.IsIndecomposable

namespace ObjectProperty

open Pretriangulated

/-- The essential image of a fully faithful triangulated functor is indecomposable if and only if
the source is. -/
theorem isIndecomposable_iff_of_eq_essImage (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
    [F.Faithful] {Q : ObjectProperty D} [Q.IsTriangulated] (hQ : Q = F.essImage) :
    IsIndecomposable Q.FullSubcategory ↔ IsIndecomposable C := by
  subst hQ
  let G : C ⥤ F.essImage.FullSubcategory := F.essImage.lift F F.obj_mem_essImage
  have : G.EssSurj := ⟨fun ⟨_, X, ⟨e⟩⟩ ↦ ⟨X, ⟨F.essImage.isoMk e⟩⟩⟩
  have : G.IsEquivalence := {}
  exact (IsIndecomposable.iff_of_isEquivalence G).symm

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
@[paper Lan26k "lem:orthogonal_basic" "(3), indecomposability"]
theorem isIndecomposable_map_iff (P : ObjectProperty C) [P.IsTriangulated] (F : C ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated] [F.Full] [F.Faithful] :
    IsIndecomposable (P.map F).FullSubcategory ↔ IsIndecomposable P.FullSubcategory :=
  isIndecomposable_iff_of_eq_essImage (P.ι ⋙ F) (F.essImage_ι_comp P).symm

namespace IsOrthogonalDecomposition

variable {ι : Type w} [Finite ι] {κ : Type w'} [Finite κ] {𝒜 : ι → ObjectProperty C}
  {ℬ : κ → ObjectProperty C}

/-- An orthogonal decomposition of a triangulated category induces one of every triangulated
subcategory which is closed under direct summands. -/
theorem inverseImage_ι (h : IsOrthogonalDecomposition ℬ) (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsStableUnderRetracts] : IsOrthogonalDecomposition fun j ↦ (ℬ j).inverseImage P.ι where
  isClosedUnderIsomorphisms j := have := h.isClosedUnderIsomorphisms j; inferInstance
  isTriangulated j :=
    have := h.isClosedUnderIsomorphisms j
    have := h.isTriangulated j
    inferInstance
  le_leftOrthogonal _ _ hij _ hX _ f hY :=
    P.ι.map_injective ((h.le_leftOrthogonal hij _ hX (P.ι.map f) hY).trans (P.ι.map_zero _ _).symm)
  exists_iso_biproduct X := by
    have := preservesBiproductsOfShape_of_preservesCoproductsOfShape (J := κ) P.ι
    obtain ⟨Y, hY, ⟨e⟩⟩ := h.exists_iso_biproduct X.obj
    have hP (j : κ) : P (Y j) :=
      IsStableUnderRetracts.of_biproduct P Y (P.prop_of_iso e X.2) j
    let Y' : κ → P.FullSubcategory := fun j ↦ ⟨Y j, hP j⟩
    exact ⟨Y', hY, ⟨P.ι.preimageIso (e ≪≫ (P.ι.mapBiproduct Y').symm)⟩⟩

/-- An indecomposable member of an orthogonal decomposition is contained in a member of any other
orthogonal decomposition. -/
theorem exists_le (hA : IsOrthogonalDecomposition 𝒜) (hB : IsOrthogonalDecomposition ℬ) (i : ι)
    [(𝒜 i).IsTriangulated] [IsIndecomposable (𝒜 i).FullSubcategory] : ∃ j, 𝒜 i ≤ ℬ j := by
  have := hA.isStableUnderRetracts i
  have h := hB.inverseImage_ι (𝒜 i)
  obtain ⟨j, -, hj⟩ := IsIndecomposable.existsUnique h
  refine ⟨j, fun X hX ↦ ?_⟩
  obtain ⟨Y, hY, ⟨e⟩⟩ := h.exists_iso_biproduct ⟨X, hX⟩
  exact h.prop_of_iso_biproduct (hY j) e fun l hl ↦ by_contra fun h0 ↦ hl (hj l ⟨Y l, hY l, h0⟩)

/-- A member with a nonzero object is contained in no other member. -/
theorem eq_of_le (h : IsOrthogonalDecomposition 𝒜) {i j : ι}
    (hi : ∃ X, 𝒜 i X ∧ ¬ IsZero X) (hij : 𝒜 i ≤ 𝒜 j) : i = j := by
  obtain ⟨X, hX, h0⟩ := hi
  exact by_contra fun hne ↦ h0 (h.isZero hne hX (hij _ hX))

/-- A triangulated subcategory that is an indecomposable triangulated category has a nonzero
object. -/
private theorem exists_not_isZero_of_isIndecomposable (P : ObjectProperty C) [P.IsTriangulated]
    [IsIndecomposable P.FullSubcategory] : ∃ X, P X ∧ ¬ IsZero X := by
  obtain ⟨X, hX⟩ := IsIndecomposable.exists_not_isZero (C := P.FullSubcategory)
  exact ⟨X.1, X.2, fun h ↦ hX (.of_full_of_faithful_of_isZero P.ι X h)⟩

/-- **Lemma 6.8** (`lem:orthogonal_unique`): the uniqueness of the orthogonal decomposition with
indecomposable members.

Source statement: "Let $\mathcal{T}$ be a triangulated category. Suppose that
$\mathcal{T} = \oplus_{i \in I} \mathcal{A}_i$ and $\mathcal{T} = \oplus_{j \in J} \mathcal{B}_j$
are orthogonal decompositions. Assume that every $\mathcal{A}_i$ and every $\mathcal{B}_j$ is
indecomposable. Then there exists a unique bijection $\sigma\colon I \to J$ where
$\mathcal{A}_i = \mathcal{B}_{\sigma(i)}$ for every $i \in I$."

That the members are triangulated subcategories is part of an orthogonal decomposition; it is
assumed separately so that the members are triangulated categories in the statement. -/
@[paper Lan26k "lem:orthogonal_unique"]
theorem existsUnique_equiv (hA : IsOrthogonalDecomposition 𝒜) (hB : IsOrthogonalDecomposition ℬ)
    [∀ i, (𝒜 i).IsTriangulated] [∀ j, (ℬ j).IsTriangulated]
    [∀ i, IsIndecomposable (𝒜 i).FullSubcategory] [∀ j, IsIndecomposable (ℬ j).FullSubcategory] :
    ∃! σ : ι ≃ κ, ∀ i, 𝒜 i = ℬ (σ i) := by
  choose σ hσ using fun i ↦ hA.exists_le hB i
  choose τ hτ using fun j ↦ hB.exists_le hA j
  have hτσ (i : ι) : τ (σ i) = i := (hA.eq_of_le (exists_not_isZero_of_isIndecomposable _)
    ((hσ i).trans (hτ (σ i)))).symm
  have hστ (j : κ) : σ (τ j) = j := (hB.eq_of_le (exists_not_isZero_of_isIndecomposable _)
    ((hτ j).trans (hσ (τ j)))).symm
  have h (i : ι) : 𝒜 i = ℬ (σ i) :=
    le_antisymm (hσ i) ((hτ (σ i)).trans (congrArg 𝒜 (hτσ i)).le)
  exact ⟨⟨σ, τ, hτσ, hστ⟩, h, fun σ' hσ' ↦ Equiv.ext fun i ↦
    hB.eq_of_le (exists_not_isZero_of_isIndecomposable _) ((hσ' i).symm.trans (h i)).le⟩

end IsOrthogonalDecomposition

end ObjectProperty

end CategoryTheory
