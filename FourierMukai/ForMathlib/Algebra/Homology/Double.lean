/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Complexes with two terms

Mathlib's `HomologicalComplex.double f h` is the complex with the only nonzero differential
`f : X₀ ⟶ X₁`.  This file shows that additive functors carry it to the complex of the image of `f`,
and that for a short exact sequence `0 → X₀ → X₁ → Z → 0` the complex `X₀ ⟶ X₁` in degrees `-1` and
`0` is a resolution of `Z`.

## Main definitions

* `HomologicalComplex.mapDoubleIso`: the image of `X₀ ⟶ X₁` under an additive functor.
* `CochainComplex.doubleToSingle`: the morphism from `X₀ ⟶ X₁` to `Z`.

## Main results

* `CochainComplex.quasiIso_doubleToSingle`: it is a quasi-isomorphism.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

namespace HomologicalComplex

variable {C D ι : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive] {X₀ X₁ : C} (f : X₀ ⟶ X₁)
  {c : ComplexShape ι} {i₀ i₁ : ι} (hi : c.Rel i₀ i₁) (h : i₀ ≠ i₁)

/-- The comparison morphism of `mapDoubleIso`. -/
def mapDoubleHom : double (F.map f) hi ⟶ (F.mapHomologicalComplex c).obj (double f hi) :=
  mkHomFromDouble hi h (F.map (doubleXIso₀ f hi).inv) (F.map (doubleXIso₁ f hi h).inv)
    (by
      rw [Functor.mapHomologicalComplex_obj_d, ← F.map_comp, ← F.map_comp, double_d f hi h,
        Iso.inv_hom_id_assoc])
    (fun k _ ↦ by
      rw [Functor.mapHomologicalComplex_obj_d, double_d_eq_zero₀ f hi i₁ k h.symm, F.map_zero,
        comp_zero])

/-- For an additive functor `F`, the comparison morphism from the complex `F X₀ ⟶ F X₁` to the image
under `F` of the complex `X₀ ⟶ X₁` is an isomorphism in each degree. -/
lemma isIso_mapDoubleHom_f (k : ι) : IsIso ((mapDoubleHom F f hi h).f k) := by
  by_cases h₀ : k = i₀
  · subst h₀
    rw [mapDoubleHom, mkHomFromDouble_f₀]
    infer_instance
  by_cases h₁ : k = i₁
  · subst h₁
    rw [mapDoubleHom, mkHomFromDouble_f₁]
    infer_instance
  · exact ((isZero_double_X (F.map f) hi k h₀ h₁).isIso
      (F.map_isZero (isZero_double_X f hi k h₀ h₁)) _)

/-- An additive functor `F` carries the complex `X₀ ⟶ X₁` to the complex `F X₀ ⟶ F X₁`. -/
def mapDoubleIso :
    (F.mapHomologicalComplex c).obj (double f hi) ≅ double (F.map f) hi :=
  haveI := isIso_mapDoubleHom_f F f hi h
  haveI := HomologicalComplex.Hom.isIso_of_components (mapDoubleHom F f hi h)
  (asIso (mapDoubleHom F f hi h)).symm

variable {f} {Y₀ Y₁ : C} {g : Y₀ ⟶ Y₁}

/-- The morphism from `X₀ ⟶ X₁` to `Y₀ ⟶ Y₁` given by a commutative square. -/
def doubleHom (e₀ : X₀ ⟶ Y₀) (e₁ : X₁ ⟶ Y₁) (w : e₀ ≫ g = f ≫ e₁) : double f hi ⟶ double g hi :=
  mkHomFromDouble hi h (e₀ ≫ (doubleXIso₀ g hi).inv) (e₁ ≫ (doubleXIso₁ g hi h).inv)
    (by rw [double_d g hi h, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% w])
    (fun k _ ↦ by rw [double_d_eq_zero₀ g hi i₁ k h.symm, comp_zero])

/-- The isomorphism between the complexes `X₀ ⟶ X₁` and `Y₀ ⟶ Y₁` given by an isomorphism of
arrows. -/
def doubleIso (e₀ : X₀ ≅ Y₀) (e₁ : X₁ ≅ Y₁) (w : e₀.hom ≫ g = f ≫ e₁.hom) :
    double f hi ≅ double g hi where
  hom := doubleHom hi h e₀.hom e₁.hom w
  inv := doubleHom hi h e₀.inv e₁.inv (by rw [Iso.eq_comp_inv, Category.assoc, ← w,
    Iso.inv_hom_id_assoc])
  hom_inv_id := from_double_hom_ext (by simp [doubleHom]) (by simp [doubleHom])
  inv_hom_id := from_double_hom_ext (by simp [doubleHom]) (by simp [doubleHom])

end HomologicalComplex

namespace CochainComplex

open HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C] (S : ShortComplex C)

/-- In the shape of cochain complexes indexed by the integers, the degree `0` follows the degree
`-1`. -/
lemma rel_neg_one_zero : (ComplexShape.up ℤ).Rel (-1) 0 :=
  rfl

/-- For a complex `X₀ ⟶ X₁ ⟶ Z`, the morphism from the complex `X₀ ⟶ X₁` in degrees `-1` and `0`
to `Z` in degree `0`. -/
def doubleToSingle : double S.f rel_neg_one_zero ⟶ (single C (ComplexShape.up ℤ) 0).obj S.X₃ :=
  mkHomFromDouble rel_neg_one_zero (by decide) 0 (S.g ≫ (singleObjXSelf _ 0 S.X₃).inv)
    (by rw [zero_comp, S.zero_assoc, zero_comp]) (fun k _ ↦ by rw [single_obj_d, comp_zero])

variable {S}

private lemma exactAt_double_neg_one (hS : S.ShortExact) :
    (double S.f rel_neg_one_zero).ExactAt (-1) := by
  have := hS.mono_f
  rw [exactAt_iff' _ (-2) (-1) 0 (by simp) (by simp), ShortComplex.exact_iff_mono]
  · change Mono ((double S.f rel_neg_one_zero).d (-1) 0)
    rw [double_d S.f rel_neg_one_zero (by decide)]
    infer_instance
  · exact (isZero_double_X S.f rel_neg_one_zero (-2) (by decide) (by decide)).eq_of_src _ _

/-- In degree `0` the morphism from the complex $X_0\to X_1$, placed in degrees `-1` and `0`, to
$Z[0]$ is the given morphism $X_1\to Z$, up to the identifications of the terms of degree `0`. -/
lemma doubleToSingle_f_zero :
    (doubleToSingle S).f 0 = (doubleXIso₁ S.f rel_neg_one_zero (by decide)).hom ≫
      S.g ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 S.X₃).inv :=
  mkHomFromDouble_f₁ _ _ _ _ _ _

private lemma double_d_comp_doubleToSingle_f :
    (double S.f rel_neg_one_zero).d (-1) 0 ≫ (doubleToSingle S).f 0 = 0 := by
  rw [← (doubleToSingle S).comm, single_obj_d, comp_zero]

private lemma exact_double_d_doubleToSingle_f (hS : S.ShortExact) :
    (ShortComplex.mk _ _ (double_d_comp_doubleToSingle_f (S := S))).Exact ∧
      Epi ((doubleToSingle S).f 0) := by
  have := hS.epi_g
  constructor
  · let e : ShortComplex.mk _ _ (double_d_comp_doubleToSingle_f (S := S)) ≅ S :=
      ShortComplex.isoMk (doubleXIso₀ S.f rel_neg_one_zero)
        (doubleXIso₁ S.f rel_neg_one_zero (by decide))
          (singleObjXSelf (ComplexShape.up ℤ) 0 S.X₃)
            (by simp [double_d S.f rel_neg_one_zero (by decide)]) (by simp [doubleToSingle_f_zero])
    exact (ShortComplex.exact_iff_of_iso e).2 hS.exact
  · rw [doubleToSingle_f_zero]
    infer_instance

/-- For a short exact sequence `0 → X₀ → X₁ → Z → 0`, the complex `X₀ ⟶ X₁` in degrees `-1` and `0`
is a resolution of `Z`. -/
theorem quasiIso_doubleToSingle (hS : S.ShortExact) : QuasiIso (doubleToSingle S) where
  quasiIsoAt n := by
    by_cases h₀ : n = 0
    · subst h₀
      rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp), ShortComplex.quasiIso_iff_of_zeros' _
        (double_d_eq_zero₀ S.f rel_neg_one_zero 0 1 (by decide))
          (single_obj_d (ComplexShape.up ℤ) 0 S.X₃ (-1) 0)
            (single_obj_d (ComplexShape.up ℤ) 0 S.X₃ 0 1)]
      exact exact_double_d_doubleToSingle_f hS
    · rw [quasiIsoAt_iff_exactAt' (hL := exactAt_single_obj _ _ _ _ h₀)]
      by_cases h₁ : n = -1
      · subst h₁
        exact exactAt_double_neg_one hS
      · exact .of_isZero (isZero_double_X S.f rel_neg_one_zero n h₁ h₀)

end CochainComplex
