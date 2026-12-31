/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TwistHomBounded
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DerivedTensorSymmetry
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFullyFaithful.AmpleEmbedding
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.Orlov.StageAugmentation
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.TwistDetection

/-!
# The stages of the resolution of the diagonal at high twists

Let `X` be a proper scheme over a field `k` with structure morphism `f` and an ample invertible
module `𝓛`, and `ℰ` a finite locally free module on `X`. For large `l` the complex `Rf_*(𝓛^l ⊗ ℰ)`
is a finite sum of copies of `𝒪_{Spec k}[0]`, by Serre vanishing, and extensions of `𝓛^l[0]` by
complexes in low degrees split.

## Main definitions

* `AlgebraicGeometry.twistPerfect`: the perfect complex `𝓛^l[0]`.

## Main results

* `AlgebraicGeometry.exists_forall_isLE_pushforwardTensor_twistPerfect`: Serre vanishing.
* `AlgebraicGeometry.exists_forall_kernelIntegralTransform_twistPerfect`: the transforms by `𝓛^l` of
  a coherent sheaf on `X ×_k X`.
* `AlgebraicGeometry.exists_forall_distTriang_twistPerfect`: the splitting of extensions of `𝓛^l`.

## References

* [Bal09, Lemma 7.7]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.Ample
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {A : Over (Spec (.of k))}

section Twist

variable (L : A.left.Modules) [IsInvertibleModule A.left L]

/-- The perfect complex `𝓛^l[0]`, for an invertible module `𝓛` and an integer `l`.  An abbreviation,
so that a morphism of these complexes is a morphism of the objects `tensorPowQCoh L l` of
`D_QCoh(𝒪_X)`, which have the same underlying complex. -/
noncomputable abbrev twistPerfect (l : ℤ) : PerfectDerivedCategory A.left :=
  ⟨(DerivedCategory.singleFunctor A.left.Modules 0).obj (tensorPowModule A.left L l),
    isPerfect_singleFunctor_of_isFiniteLocallyFree A.left _
      (DCAG.Algebraization.isFiniteLocallyFree_tensorPowModule L l)⟩

variable [IsProper A.hom]

/-- For the left factors `ℰₙ` of a resolution of the diagonal, the complex `Rf_*(𝓛^l ⊗ ℰₙ)` has
cohomology only in degrees `≥ 0`. -/
theorem isGE_pushforwardTensor_twistPerfect (l : ℤ) (R : DiagonalResolution A.hom) (n : ℕ) :
    (pushforwardTensor (twistPerfect L l) (R.leftPerfect n)).obj.IsGE 0 :=
  DCAG.AlgebraicGeometry.ProperSupportCoherent.isGE_derivedPushforward A.hom _ 0
    (isGE_dtenR_single_of_isFlat _ inferInstance (R.left n)
      (AlgebraicGeometry.SheafOfModules.isFlat_of_isFiniteLocallyFree _
        (R.left_finiteLocallyFree n)))

/-- **Serre vanishing.** For a perfect complex `E` with cohomology only in degrees `≤ 0` and large
`l`, the complex `Rf_*(𝓛^l ⊗ E)` has cohomology only in degrees `≤ 0`. -/
theorem exists_forall_isLE_pushforwardTensor_twistPerfect (hL : IsAmple A.left L)
    (E : PerfectDerivedCategory A.left) (hE : E.obj.IsLE 0) :
    ∃ N : ℕ, ∀ l : ℕ, N ≤ l → (pushforwardTensor (twistPerfect L l) E).obj.IsLE 0 := by
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : IsNoetherian A.left := ⟨⟩
  have hcoh := DCAG.AlgebraicGeometry.PerfectCohomology.isBoundedCoherent_of_isPerfect A.left
    E.obj E.property
  obtain ⟨N, hN⟩ := exists_isZero_homology_twistedPushforward_iff A.hom L
    ((DCAG.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple A.hom L).2 hL) E.obj
    ⟨hcoh.1.2, hcoh.2⟩ 0
  refine ⟨N, fun l hl ↦ (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ ?_⟩
  refine ((hN l hl i hi.le).2 (E.obj.isZero_of_isLE 0 i hi)).of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso ((dpush A.hom).mapIso
      (derivedTensorSymmIso _ _ _)))

/-- For `W` in `D^b_coh(X ×_k X)` with cohomology only in degree `a`, the same holds for
`R pr_{2,*}(L pr_1^*𝓛^l ⊗ W)` when `l` is large. -/
theorem exists_forall_kernelIntegralTransform_twistPerfect (hL : IsAmple A.left L)
    (W : DerivedCategory (pullback A.hom A.hom).Modules) (hW : boundedCoherentDerived _ W) (a : ℤ)
    (hLE : W.IsLE a) (hGE : W.IsGE a) : ∃ N : ℕ, ∀ l : ℕ, N ≤ l →
      ((kernelIntegralTransform A.hom A.hom (twistPerfect L l).obj).obj W).IsLE a ∧
        ((kernelIntegralTransform A.hom A.hom (twistPerfect L l).obj).obj W).IsGE a := by
  obtain ⟨N, hN⟩ := exists_isZero_homology_fourierMukai_tensorPowModule_iff A.hom A.hom L hL W hW
  exact ⟨N, fun l hl ↦ ⟨(DerivedCategory.isLE_iff _ _).2 fun j hj ↦
      (hN l hl j).2 (W.isZero_of_isLE _ j hj),
    (DerivedCategory.isGE_iff _ _).2 fun j hj ↦ (hN l hl j).2 (W.isZero_of_isGE _ j hj)⟩⟩

/-- **Splitting of extensions of high twists by complexes in low degrees.** There is `d` such that,
for all `l`, a distinguished triangle `S ⟶ M ⟶ 𝓛^l[0] ⟶ S[1]` with `M` perfect and `S` in degrees
`≤ -d` has zero connecting morphism, and is a triangle of perfect complexes. -/
theorem exists_forall_distTriang_twistPerfect :
    ∃ d : ℕ, ∀ (l : ℤ) (S : DerivedCategory A.left.Modules), S.IsLE (-(d : ℤ)) →
      ∀ (M : PerfectDerivedCategory A.left) (p : M ⟶ twistPerfect L l) (i : S ⟶ M.obj) δ,
        Triangle.mk i p.hom δ ∈ distTriang (DerivedCategory A.left.Modules) →
          ∃ (hS : IsPerfect (X := A.left.toRingedSpace) S),
            Triangle.mk (ObjectProperty.homMk i : (⟨S, hS⟩ : PerfectDerivedCategory A.left) ⟶ M)
              p 0 ∈ distTriang (PerfectDerivedCategory A.left) := by
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  obtain ⟨d, hd⟩ := exists_forall_subsingleton_hom_tensorPowModule A.left L
  refine ⟨d, fun l S hS M p i δ hT ↦ ?_⟩
  have hS' : IsPerfect (X := A.left.toRingedSpace) S :=
    DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₁_of_distinguished
      (X := A.left.toRingedSpace) _ hT M.property (twistPerfect L l).property
  refine ⟨hS', ?_⟩
  have h₁ : (S⟦(1 : ℤ)⟧).IsLE (-(d : ℤ) - 1) :=
    DerivedCategory.TStructure.t.isLE_shift S (-(d : ℤ)) 1 (-(d : ℤ) - 1) (by lia)
  have h₂ : (S⟦(1 : ℤ)⟧).IsLE (-(d : ℤ)) :=
    DerivedCategory.TStructure.t.isLE_of_le _ (-(d : ℤ) - 1) (-(d : ℤ)) (by lia)
  have hδ : δ = 0 := (hd l (S⟦(1 : ℤ)⟧) (isQCohAll_of_isPerfect
    (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_shift (X := A.left.toRingedSpace) hS' 1))
    h₂).elim _ _
  subst hδ
  change (ObjectProperty.ι _).mapTriangle.obj _ ∈ distTriang (DerivedCategory A.left.Modules)
  refine isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl S) (Iso.refl M.obj) (Iso.refl (twistPerfect L l).obj) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp i).symm
  · exact (Category.comp_id _).trans (Category.id_comp p.hom).symm
  · simp [Functor.mapTriangle]

end Twist

end AlgebraicGeometry
