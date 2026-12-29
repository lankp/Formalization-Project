/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.Orlov.TwistedStages

/-!
# The transforms of high twists by the stages of the image system

Let `X` be a proper scheme over a field `k` with an ample invertible module `𝓛` and a resolution of
the diagonal, `Y` a `k`-scheme of finite type, and `F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` a `k`-linear
exact fully faithful functor.

## Main results

* `AlgebraicGeometry.exists_forall_iso_twistPerfect`: for `m` large and `l` large with respect to
  `m`, the image `F(𝓛^l)` is a direct summand of the transform of `𝓛^l` by the `m`-th stage of the
  image system, with complement `F(S)` for a perfect complex `S` concentrated in degree `-m`.

## References

* [Bal09, Lemma 7.7 and Corollary 7.8]
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.Ample
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [IsProper A.hom]
  (R : DiagonalResolution A.hom) (L : A.left.Modules) [IsInvertibleModule A.left L]

/-- For large `l`, the complexes `Rf_*(𝓛^l ⊗ ℰₙ)` with `n ≤ m` are in degrees `≤ 0`, and are finite
sums of copies of `𝒪_{Spec k}[0]`. -/
theorem exists_forall_iso_pushforwardTensor_twistPerfect (hL : IsAmple A.left L) (m : ℕ) :
    ∃ N : ℕ, ∀ l : ℕ, N ≤ l → ∀ n : ℕ, n ≤ m →
      (pushforwardTensor (twistPerfect L l) (R.leftPerfect n)).obj.IsLE 0 ∧
        ∃ r : ℕ, Nonempty (pushforwardTensor (twistPerfect L l) (R.leftPerfect n) ≅
          ⨁ fun _ : Fin r ↦ perfectUnitSpecField (k := k)) := by
  choose N hN using fun n ↦ exists_forall_isLE_pushforwardTensor_twistPerfect L hL (R.leftPerfect n)
    (inferInstanceAs (((DerivedCategory.singleFunctor A.left.Modules 0).obj (R.left n)).IsLE 0))
  refine ⟨(Finset.range (m + 1)).sup N, fun l hl n hn ↦ ?_⟩
  have hLE := hN n l ((Finset.le_sup (Finset.mem_range_succ_iff.2 hn)).trans hl)
  have hGE := isGE_pushforwardTensor_twistPerfect L l R n
  have := isCoherent_homology_of_isPerfect' (Spec (.of k)) _
    (pushforwardTensor (twistPerfect L l) (R.leftPerfect n)).property 0
  obtain ⟨_, _⟩ := DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent
    ((DerivedCategory.homologyFunctor (Spec (.of k)).Modules 0).obj
      (pushforwardTensor (twistPerfect L l) (R.leftPerfect n)).obj)
  exact ⟨hLE, exists_iso_biproduct_perfectUnitSpecField _⟩

variable (B : Over (Spec (.of k)))
  (F : PerfectDerivedCategory A.left ⥤ PerfectDerivedCategory B.left) [F.CommShift ℤ]
  [F.IsTriangulated] (hF : letI := modulesLinear k A; letI := modulesLinear k B; F.Linear k)

/-- **[Bal09, Corollary 7.8].** There are a natural number `d` and, for every `m ≥ d`, morphisms
`p_K : Ψ'_K(Mₘ[m]) ⟶ K`, natural in the perfect complex `K`, such that for large `l`

* `p` at `𝓛^l` is the projection of a decomposition `Ψ'(Mₘ[m]) ≅ S ⊞ 𝓛^l[0]` with `S` perfect and
  concentrated in degree `-m`;
* `F(Ψ'(Mₘ[m]))` is isomorphic to the transform of `𝓛^l` by `Kₘ[m]`, compatibly with the maps from
  `F(Ψ'(ℰ₀ ⊠ 𝒢₀)) ≅ Ψ(ℰ₀ ⊠ F(𝒢₀))`.

Source statement: "There is an $M$ (depending on $m$) so that, for any $l>M$,
$\Phi_{E'_m}(\mathcal{O}_X(l))\cong F(S_{k,m-1}[m]\oplus\mathcal{O}_X(l))$."  The naturality of `p`
and the compatibility are those which the proof of [Bal09, Lemma 7.11] uses. -/
@[paper Bal09 "7.8" "projective source"]
theorem exists_forall_iso_twistPerfect (hL : IsAmple A.left L) (hFF : F.FullyFaithful) :
    ∃ d : ℕ, ∀ m : ℕ, d ≤ m →
      ∃ p : ∀ K : PerfectDerivedCategory A.left,
        (perfectKernelTransform K).obj ((R.perfectBoxPostnikov.obj m)⟦(m : ℤ)⟧) ⟶ K,
      (∀ {K K' : PerfectDerivedCategory A.left} (a : K ⟶ K'),
        (perfectKernelTransformMap a).app _ ≫ p K' = p K ≫ a) ∧
      ∃ N : ℕ, ∀ l : ℕ, N ≤ l →
        (∃ (S : PerfectDerivedCategory A.left) (j : S ⟶ _), S.obj.IsLE (-(m : ℤ)) ∧
          S.obj.IsGE (-(m : ℤ)) ∧ Triangle.mk j (p (twistPerfect L l)) 0 ∈
            distTriang (PerfectDerivedCategory A.left)) ∧
        ∃ (r : ℕ) (e : pushforwardTensor (twistPerfect L l) (R.leftPerfect 0) ≅
            ⨁ fun _ : Fin r ↦ perfectUnitSpecField (k := k))
          (γ : (F.obj ((perfectKernelTransform (twistPerfect L l)).obj
              ((R.perfectBoxPostnikov.obj m)⟦(m : ℤ)⟧))).obj ≅
            (kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).obj
              (((R.transformedPostnikov B F hF hFF).obj m)⟦(m : ℤ)⟧)),
          (F.map ((perfectKernelTransform (twistPerfect L l)).map
              (R.perfectBoxPostnikov.fromZero m))).hom ≫ γ.hom =
            (functorBoxTransformIso B F (twistPerfect L l) (R.leftPerfect 0)
              (rightPerfect A R R.isPerfect_single_right 0) e).hom ≫
              (kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).map
                ((R.transformedPostnikov B F hF hFF).fromZero m) := by
  obtain ⟨d, hd⟩ := exists_forall_distTriang_twistPerfect L
  refine ⟨d + 1, fun m hm ↦ ?_⟩
  obtain ⟨W, p, hW, hLE, hGE, hp, hT⟩ := R.exists_stageAugmentation m (by lia)
  obtain ⟨N₁, h₁⟩ := exists_forall_kernelIntegralTransform_twistPerfect L hL W hW _ hLE hGE
  obtain ⟨N₂, h₂⟩ := exists_forall_iso_pushforwardTensor_twistPerfect R L hL m
  refine ⟨p, hp, max N₁ N₂, fun l hl ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨hS₁, hS₂⟩ := h₁ l (by lia)
    obtain ⟨i, δ, hT⟩ := hT (twistPerfect L l)
    obtain ⟨hS, h⟩ := hd l _ (DerivedCategory.TStructure.t.isLE_of_le _ (-(m : ℤ)) (-(d : ℤ))
      (by lia)) _ _ i δ hT
    exact ⟨_, _, hS₁, hS₂, h⟩
  · choose hLE r e using h₂ l (by lia)
    obtain ⟨γ, hγ⟩ := R.exists_iso_transformedPostnikov (twistPerfect L l) B F hF hFF m r
      (fun n hn ↦ (e n hn).some) hLE fun n _ ↦ isGE_pushforwardTensor_twistPerfect L l R n
    exact ⟨_, _, γ, hγ⟩

end AlgebraicGeometry
