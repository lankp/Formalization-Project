/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.Defs

/-!
# Trinatural transformations and the iso-locus of a natural transformation

This file has the identity and the composition of the trinatural transformations of Definition B.6
and proves the triangulated part of Lemma 2.3(2) of

  E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*.

[GL26] works with the 2-category `Triang` of triangulated categories, whose 2-morphisms are
*trinatural* transformations (Definition B.6).  We take the following equivalent formulation: a
trinatural transformation `F ⟶ G` between triangulated functors is a natural transformation whose
components are compatible with the translation (the `CommShift` isomorphisms of Mathlib) and which,
on every distinguished triangle, is induced by a morphism of triangles.  The 2-categories of
Appendix B are in `library/TriangulatedCategories/TwoCategory/`.

## Main results

* `Trinatural.isIso_app_shift` : the iso-locus is stable under shifts.
* `Trinatural.isIso_app_zero` : the iso-locus contains a zero object.
* `Trinatural.isIso_app_of_distinguished` : the iso-locus is closed under cones
  (Lemma 2.3(2)).
* `Trinatural.isoLocus_isTriangulated` : the iso-locus is a triangulated
  subcategory (the triangulated part of Lemma 2.3(2)).

The thickness part of Lemma 2.3(2) (closure under direct summands) is
`Trinatural.isIso_app_of_isIso_app_biprod_left`
(`library/TriangulatedCategories/Generation/Thickness.lean`).

## Implementation notes

Mathlib's `ObjectProperty.IsTriangulated` does not ask for closure under direct
summands, so the triangulated part is exactly what is proved below.

## References

* [Guisado Villalgordo, Lank, *Relative Fourier--Mukai theory for algebraic spaces*]
-/

@[expose] public section

namespace DCAG.CategoricalPreliminaries

open CategoryTheory Limits Pretriangulated

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

namespace Trinatural

variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]

instance instCoeNatTrans : Coe (Trinatural F G) (F ⟶ G) := ⟨fun η ↦ η.toNatTrans⟩

/-- The identity trinatural transformation of a functor commuting with the shift.
(It is trinatural for any `F` with a `CommShift`, triangulatedness is not needed.) -/
def id (F : C ⥤ D) [F.CommShift ℤ] : Trinatural F F where
  app X := 𝟙 _
  naturality X Y f := by simp
  comm_shift X n := by simp
  triangle_lift T _ := ⟨𝟙 _, rfl, rfl, rfl⟩

/-- Vertical composition of trinatural transformations (the composition of 2-cells in the 2-category
`Triang` of [GL26], Definition B.8). -/
def comp {F G H : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] [H.CommShift ℤ]
    (η : Trinatural F G) (θ : Trinatural G H) : Trinatural F H where
  toNatTrans := NatTrans.vcomp η.toNatTrans θ.toNatTrans
  comm_shift X n := by
    change (F.commShiftIso n).hom.app X ≫
        (shiftFunctor D n).map (η.toNatTrans.app X ≫ θ.toNatTrans.app X) =
      (η.toNatTrans.app (X⟦n⟧) ≫ θ.toNatTrans.app (X⟦n⟧)) ≫
        (H.commShiftIso n).hom.app X
    rw [Functor.map_comp, reassoc_of% η.comm_shift X n, θ.comm_shift X n, Category.assoc]
  triangle_lift T hT := by
    obtain ⟨θ₁, h₁, h₂, h₃⟩ := η.triangle_lift T hT
    obtain ⟨θ₂, k₁, k₂, k₃⟩ := θ.triangle_lift T hT
    refine ⟨θ₁ ≫ θ₂, ?_, ?_, ?_⟩
    · change θ₁.hom₁ ≫ θ₂.hom₁ = η.toNatTrans.app T.obj₁ ≫ θ.toNatTrans.app T.obj₁
      rw [h₁, k₁]
    · change θ₁.hom₂ ≫ θ₂.hom₂ = η.toNatTrans.app T.obj₂ ≫ θ.toNatTrans.app T.obj₂
      rw [h₂, k₂]
    · change θ₁.hom₃ ≫ θ₂.hom₃ = η.toNatTrans.app T.obj₃ ≫ θ.toNatTrans.app T.obj₃
      rw [h₃, k₃]

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] in
/-- The components of the identity trinatural transformation are identities. -/
@[simp] lemma id_app (F : C ⥤ D) [F.CommShift ℤ] (X : C) :
    (id F).toNatTrans.app X = 𝟙 _ := rfl

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] in
/-- The components of a composite of trinatural transformations are the composites of the
components. -/
@[simp] lemma comp_app {F G H : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] [H.CommShift ℤ]
    (η : Trinatural F G) (θ : Trinatural G H) (X : C) :
    (η.comp θ).toNatTrans.app X = η.toNatTrans.app X ≫ θ.toNatTrans.app X := rfl

variable (η : Trinatural F G)

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.IsTriangulated] [G.IsTriangulated] in
/-- An object lies in the iso-locus of a trinatural transformation `η` if and only if the component
of `η` at this object is an isomorphism. -/
lemma isoLocus_def (X : C) : η.isoLocus X ↔ IsIso (η.toNatTrans.app X) := Iff.rfl

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.IsTriangulated] [G.IsTriangulated] in
/-- The iso-locus is stable under shifts.  This is where compatibility with the
translation (paper, (B.1)) is used. -/
lemma isIso_app_shift (X : C) (n : ℤ) (hX : IsIso (η.toNatTrans.app X)) :
    IsIso (η.toNatTrans.app (X⟦n⟧)) := by
  have h := η.comm_shift X n
  have h' : η.toNatTrans.app (X⟦n⟧) =
      ((F.commShiftIso n).hom.app X ≫ (η.toNatTrans.app X)⟦n⟧') ≫
        ((G.commShiftIso n).app X).inv :=
    (Iso.eq_comp_inv ((G.commShiftIso n).app X)).2 h.symm
  rw [h']
  infer_instance

/-- The iso-locus contains a zero object. -/
lemma isIso_app_zero :
    ∃ (Z : C), IsZero Z ∧ IsIso (η.toNatTrans.app Z) := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
  exact ⟨Z, hZ, Limits.IsZero.isIso (Functor.map_isZero F hZ)
    (Functor.map_isZero G hZ) _⟩

/-- The iso-locus is closed under cones: this is Lemma 2.3(2), triangulated part. -/
lemma isIso_app_of_distinguished (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : IsIso (η.toNatTrans.app T.obj₁)) (h₂ : IsIso (η.toNatTrans.app T.obj₂)) :
    IsIso (η.toNatTrans.app T.obj₃) := by
  obtain ⟨θ, hθ₁, hθ₂, hθ₃⟩ := η.triangle_lift T hT
  rw [← hθ₃]
  refine isIso₃_of_isIso₁₂ θ (F.map_distinguished T hT) (G.map_distinguished T hT) ?_ ?_
  · rwa [hθ₁]
  · rwa [hθ₂]

/-- The iso-locus is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsIsoLocus : η.isoLocus.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    have h := η.toNatTrans.naturality e.hom
    have hY : η.toNatTrans.app Y =
        ((asIso (F.map e.hom)).inv ≫ (η.toNatTrans.app X ≫ G.map e.hom)) :=
      (Iso.eq_inv_comp (asIso (F.map e.hom))).2 h
    rw [isoLocus_def] at hX ⊢
    rw [hY]
    infer_instance

instance instIsStableUnderShiftIsoLocus : η.isoLocus.IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun X hX ↦
    (η.isoLocus_def _).2 (η.isIso_app_shift X n ((η.isoLocus_def X).1 hX))⟩

instance instContainsZeroIsoLocus : η.isoLocus.ContainsZero :=
  let ⟨Z, hZ, h⟩ := η.isIso_app_zero
  ⟨Z, hZ, (η.isoLocus_def Z).2 h⟩

instance instIsTriangulatedClosed₃IsoLocus : η.isoLocus.IsTriangulatedClosed₃ :=
  ObjectProperty.IsTriangulatedClosed₃.mk' fun T hT h₁ h₂ ↦ (η.isoLocus_def _).2
    (η.isIso_app_of_distinguished T hT ((η.isoLocus_def _).1 h₁) ((η.isoLocus_def _).1 h₂))

instance instIsTriangulatedClosed₂IsoLocus : η.isoLocus.IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃

/-- **Lemma 2.3(2)** (`lem:subcat_where_trinat_is_iso_is_localizing`) (triangulated part): for a
trinatural transformation `η` between triangulated functors, the full subcategory of objects at
which `η` is an isomorphism is a triangulated subcategory.

Source statement: Let $\eta\colon F\Rightarrow G$ be a trinatural transformation of triangulated
functors $\mathcal{A}\overset{F}{\underset{G}{\rightrightarrows}}\mathcal{B}$. The full subcategory
$\mathcal{A}_\eta := \{ A\in \mathcal{A} : \eta_A\textrm{ is an isomorphism} \}$ is a thick
triangulated subcategory of $\mathcal{A}$. If $\mathcal{A}$ has small coproducts and $F,G$ preserve
small coproducts, then $\mathcal{A}_\eta$ is localizing.

The source's $\xi\colon FT\cong T^\prime F$ is a `CommShift` structure
(`Functor.CommShift.ofOne`), and its trinatural transformations are given by their components
(`Trinatural.ofIsTrinatural`). -/
@[paper GL26 "lem:subcat_where_trinat_is_iso_is_localizing" "(triangulated)"]
instance isoLocus_isTriangulated : η.isoLocus.IsTriangulated := {}

end Trinatural

end DCAG.CategoricalPreliminaries
