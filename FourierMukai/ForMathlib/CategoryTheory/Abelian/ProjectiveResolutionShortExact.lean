/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.LeftDerived

/-!
# Projective resolutions of length one

A short exact sequence `0 → X₁ → X₂ → X₃ → 0` with `X₁` and `X₂` projective is a projective
resolution of `X₃` of length one.  Hence the left derived functors of an additive functor vanish on
`X₃` in degrees at least two.

## Main definitions

* `CategoryTheory.ProjectiveResolution.ofShortExact`: the resolution.

## Main results

* `CategoryTheory.ProjectiveResolution.isZero_leftDerived_obj_of_shortExact`: the vanishing.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.ProjectiveResolution

variable {C : Type*} [Category* C] [Abelian C] {S : ShortComplex C}

/-- The chain complex with a morphism `f : X₁ ⟶ X₂` from degree one to degree zero.  An
abbreviation, so that the homology of a two-term complex exists for it. -/
abbrev twoTermComplex {X₁ X₂ : C} (f : X₁ ⟶ X₂) : ChainComplex C ℕ :=
  HomologicalComplex.double f (c := ComplexShape.down ℕ) (i₀ := 1) (i₁ := 0) rfl

/-- The term of degree one of the complex `X₁ ⟶ X₂` is `X₁`. -/
def twoTermComplexXOneIso {X₁ X₂ : C} (f : X₁ ⟶ X₂) : (twoTermComplex f).X 1 ≅ X₁ :=
  HomologicalComplex.doubleXIso₀ f rfl

/-- The term of degree zero of the complex `X₁ ⟶ X₂` is `X₂`. -/
def twoTermComplexXZeroIso {X₁ X₂ : C} (f : X₁ ⟶ X₂) : (twoTermComplex f).X 0 ≅ X₂ :=
  HomologicalComplex.doubleXIso₁ f rfl (by simp)

/-- The terms of degree at least `2` of the complex $X_1\to X_2$, with $X_2$ in degree `0`, are
zero. -/
lemma isZero_twoTermComplex_X {X₁ X₂ : C} (f : X₁ ⟶ X₂) (n : ℕ) :
    IsZero ((twoTermComplex f).X (n + 2)) :=
  HomologicalComplex.isZero_double_X f rfl (n + 2) (by lia) (by lia)

/-- The differential from degree `1` to degree `0` of the complex $X_1\to X_2$ given by `f` is `f`,
up to the identifications of the terms with $X_1$ and $X_2$. -/
lemma twoTermComplex_d {X₁ X₂ : C} (f : X₁ ⟶ X₂) :
    (twoTermComplex f).d 1 0 = (twoTermComplexXOneIso f).hom ≫ f ≫
      (twoTermComplexXZeroIso f).inv :=
  HomologicalComplex.double_d f rfl (by simp)

variable (S) in
/-- The augmentation of the complex `X₁ ⟶ X₂` to `X₃`. -/
def twoTermAugmentation : twoTermComplex S.f ⟶ (ChainComplex.single₀ C).obj S.X₃ :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨(twoTermComplexXZeroIso S.f).hom ≫ S.g, by simp [twoTermComplex_d]⟩

/-- In degree `0` the augmentation of the complex $X_1\to X_2$ to $X_3$ is the given morphism
$X_2\to X_3$, up to the identification of the term of degree `0` with $X_2$. -/
lemma twoTermAugmentation_f_zero : (twoTermAugmentation S).f 0 =
    (twoTermComplexXZeroIso S.f).hom ≫ S.g :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

/-- For a short exact sequence, the augmentation `(X₁ ⟶ X₂) ⟶ X₃` is a quasi-isomorphism. -/
lemma quasiIso_twoTermAugmentation (hS : S.ShortExact) : QuasiIso (twoTermAugmentation S) := by
  have := hS.mono_f
  have := hS.epi_g
  rw [quasiIso_iff]
  rintro (_ | _ | i)
  · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · refine ⟨ShortComplex.exact_of_iso (ShortComplex.isoMk
        (twoTermComplexXOneIso S.f).symm (twoTermComplexXZeroIso S.f).symm (Iso.refl _) ?_ ?_)
          hS.exact, ?_⟩
      · exact (Iso.inv_comp_eq _).2 (twoTermComplex_d S.f)
      · exact ((congrArg (_ ≫ ·) twoTermAugmentation_f_zero).trans
          (Iso.inv_hom_id_assoc _ _)).trans (Category.comp_id _).symm
      · have : Epi ((twoTermAugmentation S).f 0) := by
          rw [twoTermAugmentation_f_zero]
          exact epi_comp (twoTermComplexXZeroIso S.f).hom S.g
        exact this
    · exact (twoTermComplex S.f).shape 0 0 (by simp)
    · exact HomologicalComplex.single_obj_d (c := ComplexShape.down ℕ) _ _ _ _
    · exact HomologicalComplex.single_obj_d (c := ComplexShape.down ℕ) _ _ _ _
  · rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)]
    refine (ShortComplex.exact_iff_mono _ ((isZero_twoTermComplex_X S.f 0).eq_of_src _ _)).2 ?_
    have : Mono ((twoTermComplex S.f).d 1 0) := by
      rw [twoTermComplex_d]
      infer_instance
    exact this
  · rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _)]
    exact ShortComplex.exact_of_isZero_X₂ _ (isZero_twoTermComplex_X S.f i)

/-- A short exact sequence `0 → X₁ → X₂ → X₃ → 0` with `X₁` and `X₂` projective, as a projective
resolution of `X₃` of length one. -/
def ofShortExact (hS : S.ShortExact) [Projective S.X₁] [Projective S.X₂] :
    ProjectiveResolution S.X₃ where
  complex := twoTermComplex S.f
  projective n := by
    obtain _ | _ | n := n
    · exact Projective.of_iso (twoTermComplexXZeroIso S.f).symm inferInstance
    · exact Projective.of_iso (twoTermComplexXOneIso S.f).symm inferInstance
    · exact (isZero_twoTermComplex_X S.f n).projective
  π := twoTermAugmentation S
  quasiIso := quasiIso_twoTermAugmentation hS

/-- If `0 → X₁ → X₂ → X₃ → 0` is exact with `X₁` and `X₂` projective, the left derived functors of
an additive functor vanish on `X₃` in degrees at least two. -/
theorem isZero_leftDerived_obj_of_shortExact [HasProjectiveResolutions C] (hS : S.ShortExact)
    [Projective S.X₁] [Projective S.X₂] {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D)
    [F.Additive] (n : ℕ) : IsZero ((F.leftDerived (n + 2)).obj S.X₃) := by
  refine IsZero.of_iso ?_ ((ofShortExact hS).isoLeftDerivedObj F (n + 2))
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    (F.map_isZero (isZero_twoTermComplex_X S.f n))

end CategoryTheory.ProjectiveResolution
