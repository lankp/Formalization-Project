/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.OrthogonalDecomposition.Basic

/-!
# Indecomposable objects and orthogonal decompositions

An object that is not zero and whose only idempotent endomorphisms are $0$ and $1$ is
indecomposable.  An indecomposable object lies in exactly one member of an orthogonal decomposition.
This gives the criterion of [Lan26k, Lemma 6.9] (4) for a triangulated category to be
indecomposable.

## Main results

* `CategoryTheory.indecomposable_of_forall_isIdempotentElem`: indecomposability from the
  idempotent endomorphisms.
* `CategoryTheory.Functor.forall_isIdempotentElem_map_iff`: idempotent endomorphisms under a fully
  faithful functor.
* `CategoryTheory.ObjectProperty.IsOrthogonalDecomposition.existsUnique_of_indecomposable`: an
  indecomposable object lies in exactly one member.
* `CategoryTheory.Pretriangulated.isIndecomposable_of_exists_hom_ne_zero`: the criterion.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 6.9.

## Tags

triangulated category, orthogonal decomposition, indecomposable, idempotent
-/

public section

universe w v u

namespace CategoryTheory

open Limits

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

/-- An object that is not zero and has no idempotent endomorphisms other than $0$ and $1$ is
indecomposable. -/
theorem indecomposable_of_forall_isIdempotentElem {X : C} (hX : ¬ IsZero X)
    (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) : Indecomposable X := by
  refine ⟨hX, fun Y Z φ ↦ ?_⟩
  rcases h (φ.hom ≫ biprod.fst ≫ biprod.inl ≫ φ.inv) (by simp) with h | h
  · left
    have h' := congrArg (fun e ↦ biprod.inl ≫ φ.inv ≫ e ≫ φ.hom ≫ biprod.fst) h
    simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_fst_assoc, biprod.inl_fst,
      zero_comp, comp_zero] at h'
    exact (IsZero.iff_id_eq_zero Y).2 h'
  · right
    have h' := congrArg (fun e ↦ biprod.inr ≫ φ.inv ≫ e ≫ φ.hom ≫ biprod.snd) h
    simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_fst_assoc, zero_comp,
      Category.id_comp, biprod.inr_snd] at h'
    exact (IsZero.iff_id_eq_zero Z).2 h'.symm

omit [HasBinaryBiproducts C] in
/-- Under a fully faithful functor, an object and its image have the same idempotent endomorphisms:
if those of $X$ are $0$ and $1$ only, then so are those of its image, and conversely. -/
theorem Functor.forall_isIdempotentElem_map_iff {D : Type*} [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.PreservesZeroMorphisms] (X : C) :
    (∀ e : F.obj X ⟶ F.obj X, e ≫ e = e → e = 0 ∨ e = 𝟙 _) ↔
      ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X := by
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · refine (h (F.map e) (by rw [← F.map_comp, he])).imp (fun h' ↦ F.map_injective ?_)
      fun h' ↦ F.map_injective ?_
    · rw [h', F.map_zero]
    · rw [h', F.map_id]
  · obtain ⟨e, rfl⟩ := F.map_surjective e
    refine (h e (F.map_injective (by rwa [F.map_comp]))).imp (fun h' ↦ ?_) fun h' ↦ ?_
    · rw [h', F.map_zero]
    · rw [h', F.map_id]

/-- If a direct sum is indecomposable, at most one summand is not zero. -/
theorem Indecomposable.isZero_of_iso_biproduct {ι : Type w} {X : C}
    (hX : Indecomposable X) {Y : ι → C} [HasBiproduct Y] {i : ι}
    [HasBiproduct (Subtype.restrict (· ≠ i) Y)] (e : X ≅ ⨁ Y) (hi : ¬ IsZero (Y i)) {j : ι}
    (hj : j ≠ i) : IsZero (Y j) := by
  classical
  let b : BinaryBicone (Y i) (⨁ Subtype.restrict (· ≠ i) Y) :=
    { pt := ⨁ Y
      fst := biproduct.π Y i
      snd := biproduct.toSubtype Y (· ≠ i)
      inl := biproduct.ι Y i
      inr := biproduct.fromSubtype Y (· ≠ i)
      inl_fst := by simp
      inl_snd := by
        ext l
        simp
      inr_fst := by
        ext l
        simp
      inr_snd := by simp }
  have hb : b.IsBilimit := isBinaryBilimitOfTotal b <| by
    refine biproduct.hom_ext _ _ fun l ↦ ?_
    change (biproduct.π Y i ≫ biproduct.ι Y i + biproduct.toSubtype Y (· ≠ i) ≫
      biproduct.fromSubtype Y (· ≠ i)) ≫ biproduct.π Y l = 𝟙 _ ≫ biproduct.π Y l
    rw [Preadditive.add_comp, Category.assoc, biproduct.toSubtype_fromSubtype, biproduct.map_π,
      Category.id_comp]
    obtain rfl | hl := eq_or_ne l i
    · simp
    · simp [hl, biproduct.ι_π_ne Y hl.symm]
  have h := (hX.2 _ _ (e ≪≫ biprod.uniqueUpToIso _ _ hb)).resolve_left hi
  refine (IsZero.iff_id_eq_zero (Y j)).2 ((biproduct.ι_π_self Y j).symm.trans ?_)
  rw [← biproduct.ι_fromSubtype Y (· ≠ i) ⟨j, hj⟩, h.eq_of_src (biproduct.fromSubtype Y _) 0,
    comp_zero, zero_comp]

end Preadditive

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An indecomposable object lies in exactly one member of an orthogonal decomposition. -/
theorem ObjectProperty.IsOrthogonalDecomposition.existsUnique_of_indecomposable {ι : Type w}
    [Finite ι] {𝒜 : ι → ObjectProperty C} (h : IsOrthogonalDecomposition 𝒜) {X : C}
    (hX : Indecomposable X) : ∃! i, 𝒜 i X := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := h.exists_iso_biproduct X
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsZero (Y i) := by
    by_contra h0
    push Not at h0
    refine hX.1 (IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 ?_) e)
    exact biproduct.hom_ext _ _ fun i ↦ (h0 i).eq_of_tgt _ _
  exact ⟨i, h.prop_of_iso_biproduct (hY i) e fun _ hl ↦ hX.isZero_of_iso_biproduct e hi hl,
    fun j hj ↦ by_contra fun hji ↦ hX.1 (h.isZero hji hj
      (h.prop_of_iso_biproduct (hY i) e fun _ hl ↦ hX.isZero_of_iso_biproduct e hi hl))⟩

/-- **A criterion for indecomposability** ([Lan26k, Lemma 6.9 (4), proof]).  Let $O$ and
$K_x$, for $x$ in some set, be indecomposable objects of a triangulated category $\mathcal{T}$ with
$\operatorname{Hom}(O, K_x) \ne 0$ for all $x$.  If every nonzero object of $\mathcal{T}$
has a nonzero morphism to some $K_x[n]$, then $\mathcal{T}$ is indecomposable. -/
theorem Pretriangulated.isIndecomposable_of_exists_hom_ne_zero {O : C} (hO : Indecomposable O)
    {κ : Type*} {K : κ → C} (hK : ∀ x, Indecomposable (K x)) (hOK : ∀ x, ∃ f : O ⟶ K x, f ≠ 0)
    (hF : ∀ F : C, ¬ IsZero F → ∃ (x : κ) (n : ℤ) (f : F ⟶ (K x)⟦n⟧), f ≠ 0) :
    IsIndecomposable C where
  exists_not_isZero := ⟨O, hO.1⟩
  existsUnique_of_isOrthogonalDecomposition {ι _ 𝒜} h := by
    obtain ⟨i, hi, -⟩ := h.existsUnique_of_indecomposable hO
    refine ⟨i, ⟨O, hi, hO.1⟩, ?_⟩
    rintro l ⟨F, hFl, hF0⟩
    by_contra hl
    obtain ⟨x, n, f, hf⟩ := hF F hF0
    obtain ⟨j, hj, -⟩ := h.existsUnique_of_indecomposable (hK x)
    obtain rfl : i = j := by
      by_contra hij
      obtain ⟨g, hg⟩ := hOK x
      exact hg (h.le_leftOrthogonal hij O hi g hj)
    have := h.isTriangulated i
    exact hf (h.le_leftOrthogonal hl F hFl f ((𝒜 i).le_shift n _ hj))

end CategoryTheory
