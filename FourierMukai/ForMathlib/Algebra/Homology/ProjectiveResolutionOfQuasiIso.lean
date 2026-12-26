/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution

/-!
# Projective resolutions from cochain complexes in nonpositive degrees

Let `K` be a cochain complex in an abelian category which is zero in positive degrees, and
`f : K ⟶ Z[0]` a quasi-isomorphism to an object `Z` placed in degree `0`.  The chain complex
$\cdots \to K^{-1} \to K^0$ is then a resolution of `Z`, and a projective resolution when the
terms of `K` are projective.

## Main definitions

* `CochainComplex.restrictionToSingle₀`: the morphism from the chain complex
  $\cdots \to K^{-1} \to K^0$ to `Z` in degree `0` induced by `f`.
* `CochainComplex.projectiveResolutionOfQuasiIso`: the projective resolution of `Z` with term
  $K^{-n}$ in homological degree `n`.

## Main results

* `CochainComplex.quasiIso_restrictionToSingle₀`: the induced morphism of chain complexes is a
  quasi-isomorphism.

## Implementation notes

The chain complex is `K.restriction ComplexShape.embeddingDownNat`, so that its term in degree `n`
is `K.X (-n)` and its differentials are those of `K`.

## Tags

projective resolution, quasi-isomorphism, cochain complex
-/

@[expose] public section

universe v u

open CategoryTheory Limits

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ) {Z : C}
  (f : K ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj Z)

/-- A morphism from a cochain complex `K` to an object `Z` in degree `0` induces a morphism from
the chain complex $\cdots \to K^{-1} \to K^0$ to `Z` in degree `0`. -/
noncomputable def restrictionToSingle₀ :
    K.restriction ComplexShape.embeddingDownNat ⟶ (ChainComplex.single₀ C).obj Z :=
  HomologicalComplex.mkHomToSingle
    (f.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z).hom) fun i hi ↦ by
      obtain rfl : i = 1 := by simpa using hi.symm
      exact (f.comm_assoc _ _ _).symm.trans <| (congrArg (f.f _ ≫ ·) <|
        (congrArg (· ≫ _) (HomologicalComplex.single_obj_d ..)).trans zero_comp).trans comp_zero

/-- The component in degree `0` of `CochainComplex.restrictionToSingle₀` is the component of the
given morphism in degree `0`. -/
@[simp]
theorem restrictionToSingle₀_f_zero :
    (K.restrictionToSingle₀ f).f 0 =
      (f.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z).hom) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Z).inv :=
  HomologicalComplex.mkHomToSingle_f _ _

variable [QuasiIso f]

include f in
/-- If a cochain complex `K` is quasi-isomorphic to an object in degree `0`, the chain complex
$\cdots \to K^{-1} \to K^0$ is exact in positive degrees. -/
theorem exactAt_restriction_embeddingDownNat_succ (n : ℕ) :
    (K.restriction ComplexShape.embeddingDownNat).ExactAt (n + 1) := by
  have h : K.ExactAt (-((n + 1 : ℕ) : ℤ)) :=
    (quasiIsoAt_iff_exactAt' f _ (HomologicalComplex.exactAt_single_obj _ _ _ _ (by lia))).1
      inferInstance
  exact (HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)).2
    ((K.exactAt_iff' (-((n + 2 : ℕ) : ℤ)) (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ))
      (by simp only [CochainComplex.prev, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; lia)
      (by simp)).1 h)

variable [K.IsStrictlyLE 0]

/-- For a quasi-isomorphism `f` from a cochain complex `K` in degrees $\le 0$ to an object `Z` in
degree `0`, the sequence $K^{-1} \to K^0 \to Z$ is exact and $K^0 \to Z$ is an epimorphism. -/
private theorem exact_and_epi_of_quasiIso_single :
    (ShortComplex.mk (K.d (-1) 0) (f.f 0)
      (by rw [← f.comm, HomologicalComplex.single_obj_d, comp_zero])).Exact ∧ Epi (f.f 0) :=
  (ShortComplex.quasiIso_iff_of_zeros'
    ((HomologicalComplex.shortComplexFunctor' C _ (-1) 0 1).map f)
    ((K.isZero_of_isStrictlyLE 0 1).eq_of_tgt _ _)
    (HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 Z (-1) 0)
    (HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0 Z 0 1)).1
    ((quasiIsoAt_iff' f (-1) 0 1 (by simp) (by simp)).1 inferInstance)

/-- For a quasi-isomorphism `f` from a cochain complex `K` in degrees $\le 0$ to an object `Z` in
degree `0`, the sequence $K^{-1} \to K^0 \to Z$ is exact. -/
theorem exact_of_quasiIso_single :
    (ShortComplex.mk (K.d (-1) 0) (f.f 0)
      (by rw [← f.comm, HomologicalComplex.single_obj_d, comp_zero])).Exact :=
  (K.exact_and_epi_of_quasiIso_single f).1

/-- For a quasi-isomorphism `f` from a cochain complex `K` in degrees $\le 0$ to an object `Z` in
degree `0`, the morphism $K^0 \to Z$ is an epimorphism. -/
theorem epi_f_zero_of_quasiIso_single : Epi (f.f 0) :=
  (K.exact_and_epi_of_quasiIso_single f).2

/-- For a quasi-isomorphism `f` from a cochain complex `K` in degrees $\le 0$ to an object `Z` in
degree `0`, the induced morphism of chain complexes is a quasi-isomorphism in degree `0`. -/
theorem quasiIsoAt_restrictionToSingle₀_zero : QuasiIsoAt (K.restrictionToSingle₀ f) 0 := by
  have hex := K.exact_of_quasiIso_single f
  have hepi := K.epi_f_zero_of_quasiIso_single f
  rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _
    (HomologicalComplex.shape _ _ _ (by simp))
    (HomologicalComplex.single_obj_d (ComplexShape.down ℕ) 0 Z 1 0)
    (HomologicalComplex.single_obj_d (ComplexShape.down ℕ) 0 Z 0 0)]
  have hπ := K.restrictionToSingle₀_f_zero f
  refine ⟨ShortComplex.exact_of_iso (ShortComplex.isoMk (Iso.refl (K.X (-1))) (Iso.refl (K.X 0))
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Z) ≪≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Z).symm) ?_ ?_) hex, ?_⟩
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (hπ.trans (Category.assoc _ _ _))
  · rw [HomologicalComplex.shortComplexFunctor'_map_τ₂, hπ]
    exact epi_comp' (epi_comp' hepi inferInstance) inferInstance

/-- For a quasi-isomorphism `f` from a cochain complex `K` in degrees $\le 0$ to an object `Z` in
degree `0`, the induced morphism from the chain complex $\cdots \to K^{-1} \to K^0$ to `Z` is a
quasi-isomorphism. -/
instance quasiIso_restrictionToSingle₀ : QuasiIso (K.restrictionToSingle₀ f) where
  quasiIsoAt n := by
    cases n with
    | zero => exact K.quasiIsoAt_restrictionToSingle₀_zero f
    | succ n =>
      exact (quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj Z n)).2
        (K.exactAt_restriction_embeddingDownNat_succ f n)

/-- A cochain complex `K` of projective objects in degrees $\le 0$ with a quasi-isomorphism to an
object `Z` in degree `0` is a projective resolution of `Z`: its term in homological degree `n` is
$K^{-n}$, with the differentials of `K`. -/
@[simps complex]
noncomputable def projectiveResolutionOfQuasiIso [∀ i, Projective (K.X i)] :
    ProjectiveResolution Z where
  complex := K.restriction ComplexShape.embeddingDownNat
  projective n := inferInstanceAs (Projective (K.X (-(n : ℤ))))
  π := K.restrictionToSingle₀ f

end CochainComplex
