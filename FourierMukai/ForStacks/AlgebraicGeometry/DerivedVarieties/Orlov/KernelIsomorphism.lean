/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.DerivedVarieties.Orlov.KernelCohomology
public import FourierMukai.ForStacks.AlgebraicGeometry.ResolutionsAndBounds.DiagonalResolution
public import FourierMukai.Tags.Attribute
public import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedSerreInducedTStructure

/-!
# The kernel of a fully faithful functor on high twists

Let `X` be a proper scheme over a field `k` with an ample invertible module `𝓛` and a resolution of
the diagonal, `Y` a `k`-scheme of finite type, and `F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` a `k`-linear
exact fully faithful functor which sends perfect complexes concentrated in degree `0` to complexes
in degrees `a, …, b`. There is an object `E` of `D^b_coh(X ×_k Y)` with isomorphisms
`F(𝓛^l) ≅ Φ_E(𝓛^l)` for all large `l`, natural for the morphisms between the `𝓛^l`. The proof takes
for `E` the truncation in degrees `≥ a` of a stage of the image system.

## Main results

* `AlgebraicGeometry.exists_kernel_forall_iso_twistPerfect`: the kernel and the isomorphisms.

## References

* [Bal09, Lemmas 7.9 and 7.11 and Corollary 7.10]
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Stacks.Ample
open Stacks.DerivedTensor.RingedSite
open Stacks.Cohomology.PerfectComplexes (IsPerfect)
open Stacks.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [IsProper A.hom]
  (B : Over (Spec (.of k)))

/-- For `G` in `D^b_coh(X ×_k Y)` and large `l`, the bounds for the cohomology of `G` are bounds for
the cohomology of `R pr_{2,*}(L pr_1^*𝓛^l ⊗ G)`. -/
theorem exists_forall_isLE_isGE_kernelIntegralTransform (L : A.left.Modules)
    [IsInvertibleModule A.left L] (hL : IsAmple A.left L) [LocallyOfFiniteType B.hom]
    [QuasiCompact B.hom] (G : DerivedCategory (pullback A.hom B.hom).Modules)
    (hG : boundedCoherentDerived _ G) : ∃ N : ℕ, ∀ l : ℕ, N ≤ l → ∀ c : ℤ,
      (G.IsLE c → ((kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).obj G).IsLE c) ∧
        (G.IsGE c →
          ((kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).obj G).IsGE c) := by
  obtain ⟨N, hN⟩ := exists_isZero_homology_fourierMukai_tensorPowModule_iff A.hom B.hom L hL G hG
  exact ⟨N, fun l hl c ↦ ⟨fun h ↦ (DerivedCategory.isLE_iff _ _).2 fun j hj ↦
      (hN l hl j).2 (G.isZero_of_isLE c j hj),
    fun h ↦ (DerivedCategory.isGE_iff _ _).2 fun j hj ↦ (hN l hl j).2 (G.isZero_of_isGE c j hj)⟩⟩

/-- If the cohomology of `Q` in degrees `< a` is in degrees `≤ c`, then `τ_{<a} Q` is in degrees
`≤ c`. -/
theorem isLE_truncLT_obj_of_isZero_homology {W : Scheme.{u}} (Q : DerivedCategory W.Modules)
    (a c : ℤ) (h : ∀ i : ℤ, c < i → i < a →
      IsZero ((DerivedCategory.homologyFunctor W.Modules i).obj Q)) :
    ((DerivedCategory.TStructure.t.truncLT a).obj Q).IsLE c := by
  let t := DerivedCategory.TStructure.t (C := W.Modules)
  refine (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ ?_
  have hT := t.triangleLTGE_distinguished a Q
  rcases lt_or_ge i a with hia | hia
  · have h₃ : ((t.truncGE a).obj Q).IsGE a :=
      inferInstanceAs (((t.triangleLTGE a).obj Q).obj₃.IsGE a)
    exact (DerivedCategory.HomologySequence.exact₁ _ hT (i - 1) i (by lia)).isZero_of_both_isZero
      (((t.truncGE a).obj Q).isZero_of_isGE a (i - 1) (by lia)) (h i hi hia)
  · have h₁ : ((t.truncLT a).obj Q).IsLE (a - 1) :=
      inferInstanceAs (((t.triangleLTGE a).obj Q).obj₁.IsLE (a - 1))
    exact ((t.truncLT a).obj Q).isZero_of_isLE (a - 1) i (by lia)

/-- Let `Q` be in `D^b_coh(X ×_k Y)` with `τ_{<a} Q` in degrees `≤ c`. Then `τ_{≥a} Q` is in
`D^b_coh(X ×_k Y)`, and for large `l` the transforms of `𝓛^l` by `τ_{<a} Q` and `τ_{≥a} Q` are in
degrees `≤ c` and `≥ a`. -/
theorem exists_forall_isLE_isGE_kernelIntegralTransform_trunc (L : A.left.Modules)
    [IsInvertibleModule A.left L] (hL : IsAmple A.left L) [LocallyOfFiniteType B.hom]
    [QuasiCompact B.hom] {Q : DerivedCategory (pullback A.hom B.hom).Modules}
    (hQ : boundedCoherentDerived _ Q) (a c : ℤ)
    (hc : ((DerivedCategory.TStructure.t.truncLT a).obj Q).IsLE c) :
    boundedCoherentDerived _ ((DerivedCategory.TStructure.t.truncGE a).obj Q) ∧
      ∃ N : ℕ, ∀ l : ℕ, N ≤ l →
        ((kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).obj
          ((DerivedCategory.TStructure.t.truncLT a).obj Q)).IsLE c ∧
        ((kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).obj
          ((DerivedCategory.TStructure.t.truncGE a).obj Q)).IsGE a := by
  let t := DerivedCategory.TStructure.t (C := (pullback A.hom B.hom).Modules)
  have hWS := Stacks.AlgebraicGeometry.ProperSupportCoherent.isCoherent_isWeakSerre
    (pullback A.hom B.hom)
  have hGE : ((t.truncGE a).obj Q).IsGE a :=
    inferInstanceAs (((t.triangleLTGE a).obj Q).obj₃.IsGE a)
  have hE : boundedCoherentDerived _ ((t.truncGE a).obj Q) :=
    DerivedCategoryB.derivedCategoryBBounded_truncGE_obj _ hWS a Q hQ
  obtain ⟨N₁, h₁⟩ := exists_forall_isLE_isGE_kernelIntegralTransform B L hL _
    (DerivedCategoryB.derivedCategoryBBounded_truncLT_obj _ hWS a Q hQ)
  obtain ⟨N₂, h₂⟩ := exists_forall_isLE_isGE_kernelIntegralTransform B L hL _ hE
  exact ⟨hE, max N₁ N₂, fun l hl ↦ ⟨(h₁ l ((le_max_left _ _).trans hl) _).1 hc,
    (h₂ l ((le_max_right _ _).trans hl) _).2 hGE⟩⟩

/-- Let `S ⟶ M ⟶ N ⟶ S[1]` and `S' ⟶ M' ⟶ N' ⟶ S'[1]` be distinguished triangles with `S`, `S'` in
degrees `≤ c` and `N`, `N'` in degrees `≥ a`, where `c < a`. An isomorphism `M ≅ M'` induces an
isomorphism `N ≅ N'`. -/
theorem exists_iso_of_distTriang_of_isLE_of_isGE {W : Scheme.{u}}
    {T T' : Triangle (DerivedCategory W.Modules)} (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _)
    (γ : T.obj₂ ≅ T'.obj₂) (c a : ℤ) (hca : c < a) (h₁ : T.obj₁.IsLE c) (h₃ : T.obj₃.IsGE a)
    (h₁' : T'.obj₁.IsLE c) (h₃' : T'.obj₃.IsGE a) :
    ∃ f : T.obj₃ ≅ T'.obj₃, T.mor₂ ≫ f.hom = γ.hom ≫ T'.mor₂ := by
  obtain ⟨e, he⟩ := Triangulated.TStructure.triangle_iso_exists DerivedCategory.TStructure.t hT hT'
    γ c a h₁ h₃ h₁' h₃' hca
  exact ⟨Triangle.π₃.mapIso e, he ▸ e.hom.comm₂⟩

variable (R : DiagonalResolution A.hom) (L : A.left.Modules) [IsInvertibleModule A.left L]
  (F : PerfectDerivedCategory A.left ⥤ PerfectDerivedCategory B.left) [F.CommShift ℤ]
  [F.IsTriangulated] (hF : letI := modulesLinear k A; letI := modulesLinear k B; F.Linear k)

variable {F} in
omit [IsProper A.hom] in
/-- Let `S ⟶ M ⟶ N` be a split triangle of perfect complexes on `X` and `G' ⟶ G ⟶ G''` a triangle on
`X ×_k Y`. If `F(S)` and the transform of `G'` by `K` are in degrees `≤ c`, and `F(N)` and the
transform of `G''` in degrees `≥ a`, with `c < a`, then an isomorphism of `F(M)` with the transform
of `G` induces one of `F(N)` with the transform of `G''`. -/
theorem exists_iso_map_obj_of_distTriang {S M N : PerfectDerivedCategory A.left} {j : S ⟶ M}
    {p : M ⟶ N} (hS : Triangle.mk j p 0 ∈ distTriang (PerfectDerivedCategory A.left))
    {T : Triangle (DerivedCategory (pullback A.hom B.hom).Modules)} (hT : T ∈ distTriang _)
    (K : DerivedCategory A.left.Modules)
    (γ : (F.obj M).obj ≅ (kernelIntegralTransform A.hom B.hom K).obj T.obj₂) (c a : ℤ) (hca : c < a)
    (h₁ : (F.obj S).obj.IsLE c) (h₃ : (F.obj N).obj.IsGE a)
    (h₁' : ((kernelIntegralTransform A.hom B.hom K).obj T.obj₁).IsLE c)
    (h₃' : ((kernelIntegralTransform A.hom B.hom K).obj T.obj₃).IsGE a) :
    ∃ f : (F.obj N).obj ≅ (kernelIntegralTransform A.hom B.hom K).obj T.obj₃,
      (F.map p).hom ≫ f.hom = γ.hom ≫ (kernelIntegralTransform A.hom B.hom K).map T.mor₂ :=
  exists_iso_of_distTriang_of_isLE_of_isGE
    ((F ⋙ ObjectProperty.ι _).map_distinguished _ hS)
    ((kernelIntegralTransform A.hom B.hom K).map_distinguished _ hT) γ c a hca h₁ h₃ h₁' h₃'

/-- Pasting of the five squares behind `map_comp_hom_comp_map_eq`. -/
private theorem paste {C : Type*} [Category C] {X X' Y' U V V' Z Z' W : C} (α : X ⟶ X')
    (β : X' ⟶ Y') (γ' : Y' ⟶ Z') (q : Z' ⟶ W) (α' : X ⟶ U) (r' : U ⟶ Y') (c' : U ⟶ V')
    (s' : V' ⟶ Z') (c : X ⟶ V) (s : V ⟶ Z) (γ : X' ⟶ Z) (τ : V ⟶ V') (τ' : Z ⟶ Z')
    (h₁ : α ≫ β = α' ≫ r') (h₂ : r' ≫ γ' = c' ≫ s') (h₃ : α' ≫ c' = c ≫ τ) (h₄ : α ≫ γ = c ≫ s)
    (h₅ : s ≫ τ' = τ ≫ s') : α ≫ β ≫ γ' ≫ q = α ≫ γ ≫ τ' ≫ q := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, reassoc_of% h₅]

/-- Pasting of the squares behind the naturality in `exists_kernel_forall_iso_twistPerfect`. -/
private theorem paste' {C : Type*} [Category C] {M M' N N' Z Z' V V' : C} (s : N ⟶ M) (p : M ⟶ N)
    (β : M ⟶ M') (p' : M' ⟶ N') (α : N ⟶ N') (f' : N' ⟶ V') (γ' : M' ⟶ Z') (π' : Z' ⟶ V')
    (f : N ⟶ V) (γ : M ⟶ Z) (π : Z ⟶ V) {τ : Z ⟶ Z'} (τ' : V ⟶ V') (hs : s ≫ p = 𝟙 N)
    (h₂ : β ≫ p' = p ≫ α) (hf' : p' ≫ f' = γ' ≫ π') (hf : p ≫ f = γ ≫ π)
    (h₁ : β ≫ γ' ≫ π' = γ ≫ τ ≫ π') (h₃ : π ≫ τ' = τ ≫ π') : α ≫ f' = f ≫ τ' := by
  have : p ≫ α ≫ f' = p ≫ f ≫ τ' := by
    rw [← reassoc_of% h₂, hf', h₁, reassoc_of% hf, h₃]
  simpa [reassoc_of% hs] using congrArg (s ≫ ·) this

variable {L} in
omit [F.CommShift ℤ] [F.IsTriangulated] in
/-- Let `F` be fully faithful and `K` a perfect complex such that `Rf_*(K ⊗ ℰₙ)` is in degrees `≤ 0`
for `n ≤ m`. Two morphisms from `F(Ψ'_K(Mₘ[m]))` to `F(𝓛^l)` which agree on `F(Ψ'_K(ℰ₀ ⊠ 𝒢₀))` are
equal. -/
theorem hom_ext_map_perfectBoxPostnikov (hFF : F.FullyFaithful) (m : ℕ)
    (K : PerfectDerivedCategory A.left)
    (hK : ∀ n, n ≤ m → (pushforwardTensor K (R.leftPerfect n)).obj.IsLE 0) (l : ℤ)
    {x y : (F.obj ((perfectKernelTransform K).obj ((R.perfectBoxPostnikov.obj m)⟦(m : ℤ)⟧))).obj ⟶
      (F.obj (twistPerfect L l)).obj}
    (h : (F.map ((perfectKernelTransform K).map (R.perfectBoxPostnikov.fromZero m))).hom ≫ x =
      (F.map ((perfectKernelTransform K).map (R.perfectBoxPostnikov.fromZero m))).hom ≫ y) :
    x = y := by
  obtain ⟨x, rfl⟩ : ∃ u, (F.map u).hom = x := ⟨hFF.preimage (ObjectProperty.homMk x), by simp⟩
  obtain ⟨y, rfl⟩ : ∃ u, (F.map u).hom = y := ⟨hFF.preimage (ObjectProperty.homMk y), by simp⟩
  refine congrArg (fun u ↦ (F.map u).hom) (R.perfectBoxPostnikov.hom_ext_map_fromZero
    (perfectKernelTransform K) (twistPerfect L l) m (fun n hn hnm f ↦ ?_) (hFF.map_injective ?_))
  · have hl : (twistPerfect L l).obj.IsGE 0 := inferInstanceAs
      (((DerivedCategory.singleFunctor A.left.Modules 0).obj (tensorPowModule A.left L l)).IsGE 0)
    have h₀ := DiagonalResolution.subsingleton_hom_shift_of_isLE_of_isGE
      (R.isLE_transformPerfect K n (hK n hnm)) hl (n : ℤ) (by lia)
    let e := ((ObjectProperty.ι fun N : DerivedCategory A.left.Modules ↦
      IsPerfect (X := A.left.toRingedSpace) N).commShiftIso (n : ℤ)).app (R.transformPerfect K n)
    ext
    exact (cancel_epi e.inv).1 (h₀.elim _ _)
  · ext
    simpa using h

section Naturality

variable {R L B F} {hFF : F.FullyFaithful} {m : ℕ}

include hF in
/-- **Naturality of the comparison of the stages.** Let `γ` and `γ'` be isomorphisms from
`F(Ψ'(Mₘ[m]))` to the transform by `Kₘ[m]`, for perfect complexes `K` and `𝓛^l`, compatible with the
maps from `F(Ψ'(ℰ₀ ⊠ 𝒢₀))`, and let `Rf_*(K ⊗ ℰₙ)` be in degrees `≤ 0` for `n ≤ m`. For a morphism
`K ⟶ 𝓛^l` they are compatible after composition with a morphism `Kₘ[m] ⟶ E` whose transform by
`𝓛^l` is isomorphic to `F(𝓛^l)`. -/
theorem map_comp_hom_comp_map_eq {K : PerfectDerivedCategory A.left} {l : ℤ}
    (α : K ⟶ twistPerfect L l)
    (hK : ∀ n, n ≤ m → (pushforwardTensor K (R.leftPerfect n)).obj.IsLE 0) {r r' : ℕ}
    {e : pushforwardTensor K (R.leftPerfect 0) ≅
      ⨁ fun _ : Fin r ↦ perfectUnitSpecField (k := k)}
    {e' : pushforwardTensor (twistPerfect L l) (R.leftPerfect 0) ≅
      ⨁ fun _ : Fin r' ↦ perfectUnitSpecField (k := k)}
    {γ : (F.obj ((perfectKernelTransform K).obj ((R.perfectBoxPostnikov.obj m)⟦(m : ℤ)⟧))).obj ≅
      (kernelIntegralTransform A.hom B.hom K.obj).obj
        (((R.transformedPostnikov B F hF hFF).obj m)⟦(m : ℤ)⟧)}
    {γ' : (F.obj ((perfectKernelTransform (twistPerfect L l)).obj
        ((R.perfectBoxPostnikov.obj m)⟦(m : ℤ)⟧))).obj ≅
      (kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).obj
        (((R.transformedPostnikov B F hF hFF).obj m)⟦(m : ℤ)⟧)}
    (hγ : (F.map ((perfectKernelTransform K).map (R.perfectBoxPostnikov.fromZero m))).hom ≫ γ.hom =
      (functorBoxTransformIso B F K (R.leftPerfect 0)
        (rightPerfect A R R.isPerfect_single_right 0) e).hom ≫
        (kernelIntegralTransform A.hom B.hom K.obj).map
          ((R.transformedPostnikov B F hF hFF).fromZero m))
    (hγ' : (F.map ((perfectKernelTransform (twistPerfect L l)).map
        (R.perfectBoxPostnikov.fromZero m))).hom ≫ γ'.hom =
      (functorBoxTransformIso B F (twistPerfect L l) (R.leftPerfect 0)
        (rightPerfect A R R.isPerfect_single_right 0) e').hom ≫
        (kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).map
          ((R.transformedPostnikov B F hF hFF).fromZero m))
    {E : DerivedCategory (pullback A.hom B.hom).Modules}
    (π : ((R.transformedPostnikov B F hF hFF).obj m)⟦(m : ℤ)⟧ ⟶ E)
    (f' : (F.obj (twistPerfect L l)).obj ≅
      (kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).obj E) :
    (F.map ((perfectKernelTransformMap α).app
        ((R.perfectBoxPostnikov.obj m)⟦(m : ℤ)⟧))).hom ≫ γ'.hom ≫
      (kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).map π =
    γ.hom ≫ (kernelIntegralTransformMap A.hom B.hom α.hom).app _ ≫
      (kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).map π := by
  have h₁ := congrArg (fun x ↦ (F.map x).hom)
    ((perfectKernelTransformMap α).naturality (R.perfectBoxPostnikov.fromZero m))
  have h₃ := functorBoxTransformIso_naturality_transform B F hF α (R.leftPerfect 0)
    (rightPerfect A R R.isPerfect_single_right 0) e e'
  have h₅ := (kernelIntegralTransformMap A.hom B.hom α.hom).naturality
    ((R.transformedPostnikov B F hF hFF).fromZero m)
  simp only [Functor.map_comp] at h₁
  refine (cancel_mono f'.inv).1 (hom_ext_map_perfectBoxPostnikov B R F hFF m K hK l ?_)
  have := paste _ _ _ ((kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).map π) _ _ _ _ _
    _ _ _ _ h₁ hγ' h₃ hγ h₅
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f'.inv) this).trans
    (Category.assoc _ _ _))

end Naturality

/-- **The truncation of a stage** [Bal09, Lemma 7.9]. Let `F` send perfect
complexes in degree `0` to complexes in degrees `a, …, b`. There are `m`, an object `E` of
`D^b_coh(X ×_k Y)` and a morphism `π : Kₘ[m] ⟶ E`, in the proof the projection to the truncation
`τ_{≥a}(Kₘ[m])`, such that for large `l` the projection `F(Ψ'(Mₘ[m])) ⟶ F(𝓛^l)` corresponds to the
morphism of the transforms by `Kₘ[m]` and by `E` which `π` induces.

Source statement: "There is an $N$ so that, for $l>N$, there are isomorphisms
$\tau_{\geq k_0-1}(\Phi_{E'_m}(\mathcal{O}_X(l)))\cong\Phi_E(\mathcal{O}_X(l))$."  Here the
truncation of `Φ_{E'_m}(𝓛^l)` is identified with `F(𝓛^l)`, by [Bal09, Corollary 7.8]. -/
@[paper Bal09 "7.9" "projective source"]
theorem exists_forall_iso_truncGE (hL : IsAmple A.left L) [LocallyOfFiniteType B.hom]
    [QuasiCompact B.hom] (hFF : F.FullyFaithful) {a b : ℤ}
    (hb : ∀ P : PerfectDerivedCategory A.left, P.obj.IsGE 0 → P.obj.IsLE 0 →
      (F.obj P).obj.IsGE a ∧ (F.obj P).obj.IsLE b) :
    ∃ (m : ℕ) (p : ∀ K : PerfectDerivedCategory A.left,
        (perfectKernelTransform K).obj ((R.perfectBoxPostnikov.obj m)⟦(m : ℤ)⟧) ⟶ K)
      (E : DerivedCategory (pullback A.hom B.hom).Modules)
      (π : ((R.transformedPostnikov B F hF hFF).obj m)⟦(m : ℤ)⟧ ⟶ E) (N : ℕ),
      boundedCoherentDerived _ E ∧
      (∀ {K K' : PerfectDerivedCategory A.left} (α : K ⟶ K'),
        (perfectKernelTransformMap α).app _ ≫ p K' = p K ≫ α) ∧
      ∀ l : ℕ, N ≤ l →
        (∀ n, n ≤ m → (pushforwardTensor (twistPerfect L l) (R.leftPerfect n)).obj.IsLE 0) ∧
        (∃ s, s ≫ p (twistPerfect L l) = 𝟙 _) ∧
        ∃ (r : ℕ) (e : pushforwardTensor (twistPerfect L l) (R.leftPerfect 0) ≅
            ⨁ fun _ : Fin r ↦ perfectUnitSpecField (k := k))
          (γ : (F.obj ((perfectKernelTransform (twistPerfect L l)).obj
              ((R.perfectBoxPostnikov.obj m)⟦(m : ℤ)⟧))).obj ≅
            (kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).obj
              (((R.transformedPostnikov B F hF hFF).obj m)⟦(m : ℤ)⟧))
          (f : (F.obj (twistPerfect L l)).obj ≅
            (kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).obj E),
          (F.map ((perfectKernelTransform (twistPerfect L l)).map
              (R.perfectBoxPostnikov.fromZero m))).hom ≫ γ.hom =
            (functorBoxTransformIso B F (twistPerfect L l) (R.leftPerfect 0)
              (rightPerfect A R R.isPerfect_single_right 0) e).hom ≫
              (kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).map
                ((R.transformedPostnikov B F hF hFF).fromZero m) ∧
          (F.map (p (twistPerfect L l))).hom ≫ f.hom = γ.hom ≫
            (kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).map π := by
  obtain ⟨d₁, h₁⟩ := exists_forall_iso_twistPerfect R L B F hF hL hFF
  obtain ⟨d₂, h₂⟩ := exists_forall_isZero_homology_transformedPostnikov R B F hF L hL hFF hb
  let m : ℕ := max (max d₁ d₂) ((b - a).natAbs + 1)
  have hma : b - m < a := by lia
  obtain ⟨p, hp, N₁, h₁⟩ := h₁ m (by lia)
  let t := DerivedCategory.TStructure.t (C := (pullback A.hom B.hom).Modules)
  let Q := ((R.transformedPostnikov B F hF hFF).obj m)⟦(m : ℤ)⟧
  have hQ := R.boundedCoherentDerived_transformedPostnikov B F hF hFF m
  have hT := t.triangleLTGE_distinguished a Q
  have hLT : ((t.truncLT a).obj Q).IsLE (b - m) := isLE_truncLT_obj_of_isZero_homology Q a _
    fun i hi hi' ↦ h₂ m (by lia) i (fun h ↦ (hi.trans_le h.2).false)
      fun h ↦ (hi'.trans_le h.1).false
  obtain ⟨hE, N₂, h₂⟩ :=
    exists_forall_isLE_isGE_kernelIntegralTransform_trunc B L hL hQ a (b - m) hLT
  obtain ⟨N₃, h₃⟩ := exists_forall_iso_pushforwardTensor_twistPerfect R L hL m
  refine ⟨m, p, _, (t.truncGEπ a).app Q, max (max N₁ N₂) N₃, hE, hp, fun l hl ↦ ?_⟩
  obtain ⟨⟨hl₁, hl₂⟩, hl₃⟩ : (N₁ ≤ l ∧ N₂ ≤ l) ∧ N₃ ≤ l := by
    simpa only [max_le_iff] using hl
  obtain ⟨⟨S, j, hS₁, hS₂, hTS⟩, r, e, γ, hγ⟩ := h₁ l hl₁
  obtain ⟨s, hs⟩ : ∃ s, 𝟙 (twistPerfect L l) = s ≫ p (twistPerfect L l) :=
    Triangle.coyoneda_exact₃ _ hTS (𝟙 _) comp_zero
  have hL₁ : (twistPerfect L l).obj.IsGE 0 := inferInstanceAs
    (((DerivedCategory.singleFunctor A.left.Modules 0).obj (tensorPowModule A.left L l)).IsGE 0)
  have hL₂ : (twistPerfect L l).obj.IsLE 0 := inferInstanceAs
    (((DerivedCategory.singleFunctor A.left.Modules 0).obj (tensorPowModule A.left L l)).IsLE 0)
  obtain ⟨f, hf⟩ := exists_iso_map_obj_of_distTriang B hTS hT (twistPerfect L l).obj γ (b - m) a hma
    (isGE_and_isLE_obj_of_isLE_of_isGE B hb S m hS₁ hS₂).2 (hb _ hL₁ hL₂).1
    (h₂ l hl₂).1 (h₂ l hl₂).2
  exact ⟨fun n hn ↦ (h₃ l hl₃ n hn).1, ⟨s, hs.symm⟩, r, e, γ, f, hγ, hf⟩

include hF in
/-- **A kernel for `F` on high twists** [Bal09, Lemma 7.11]. Let `F` be a
`k`-linear exact fully faithful functor on perfect complexes which sends perfect complexes in
degree `0` to complexes in degrees `a, …, b`. There are an object `E` of `D^b_coh(X ×_k Y)`, an
integer `N` and isomorphisms `F(𝓛^l) ≅ R pr_{2,*}(L pr_1^*𝓛^l ⊗ E)` for `l ≥ N`, natural for the
morphisms between the `𝓛^l`.

Source statement: "There exists a natural isomorphism of $\Phi_E$ and $F$ on the full subcategory of
$D_{perf}(X)$ whose objects are $\{\mathcal{O}_X(l)\}_{l>N}$." -/
@[paper Bal09 "7.11" "projective source"]
theorem exists_kernel_forall_iso_twistPerfect (hL : IsAmple A.left L) [LocallyOfFiniteType B.hom]
    [QuasiCompact B.hom] (hFF : F.FullyFaithful) {a b : ℤ}
    (hb : ∀ P : PerfectDerivedCategory A.left, P.obj.IsGE 0 → P.obj.IsLE 0 →
      (F.obj P).obj.IsGE a ∧ (F.obj P).obj.IsLE b) :
    ∃ E : DerivedCategory (pullback A.hom B.hom).Modules, boundedCoherentDerived _ E ∧
      ∃ (N : ℕ) (f : ∀ l : ℕ, N ≤ l → ((F.obj (twistPerfect L l)).obj ≅
        (kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).obj E)),
        ∀ (l l' : ℕ) (hl : N ≤ l) (hl' : N ≤ l') (α : twistPerfect L l ⟶ twistPerfect L l'),
          (F.map α).hom ≫ (f l' hl').hom =
            (f l hl).hom ≫ (kernelIntegralTransformMap A.hom B.hom α.hom).app E := by
  obtain ⟨R⟩ := nonempty_diagonalResolution_of_isAmple A.hom L hL
  obtain ⟨m, p, E, π, N, hE, hp, h⟩ := exists_forall_iso_truncGE B R L F hF hL hFF hb
  choose hLE hs r e γ f hγ hf using h
  refine ⟨E, hE, N, f, fun l l' hl hl' α ↦ ?_⟩
  obtain ⟨s, hs⟩ := hs l hl
  have h₁ := map_comp_hom_comp_map_eq hF α (hLE l hl) (hγ l hl) (hγ l' hl') π (f l' hl')
  have h₂ := congrArg (fun x ↦ (F.map x).hom) (hp α)
  have h₃ := (kernelIntegralTransformMap A.hom B.hom α.hom).naturality π
  have hs' := congrArg (fun x ↦ x.hom)
    ((F.map_comp _ _).symm.trans ((congrArg F.map hs).trans (F.map_id _)))
  simp only [Functor.map_comp] at h₂
  exact paste' _ _ _ _ _ _ _ _ _ _ _ _ hs' h₂ (hf l' hl') (hf l hl) h₁ h₃

include hF in
/-- **[Bal09, Corollary 7.10].** Let `F` be a `k`-linear exact fully faithful functor on perfect
complexes which sends perfect complexes in degree `0` to complexes in degrees `a, …, b`. There are
an object `E` of `D^b_coh(X ×_k Y)` and an integer `N` such that, for `l ≥ N`, the transform of
`𝓛^l` by `E` is isomorphic to `F(𝓛^l)`; so it is a perfect complex.

Source statement: "There exists an $N$ so that, for $l>N$, $F(\mathcal{O}_X(l))$ is quasi-isomorphic
to $\Phi_E(\mathcal{O}_X(l))$. Therefore, $\Phi_E(\mathcal{O}_X(l))$ is perfect for all $l>N$." -/
@[paper Bal09 "7.10" "projective source"]
theorem exists_kernel_forall_isPerfect_twistPerfect (hL : IsAmple A.left L)
    [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] (hFF : F.FullyFaithful) {a b : ℤ}
    (hb : ∀ P : PerfectDerivedCategory A.left, P.obj.IsGE 0 → P.obj.IsLE 0 →
      (F.obj P).obj.IsGE a ∧ (F.obj P).obj.IsLE b) :
    ∃ E : DerivedCategory (pullback A.hom B.hom).Modules, boundedCoherentDerived _ E ∧
      ∃ N : ℕ, ∀ l : ℕ, N ≤ l →
        Nonempty ((F.obj (twistPerfect L l)).obj ≅
          (kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).obj E) ∧
        IsPerfect (X := B.left.toRingedSpace)
          ((kernelIntegralTransform A.hom B.hom (twistPerfect L l).obj).obj E) := by
  obtain ⟨E, hE, N, f, -⟩ := exists_kernel_forall_iso_twistPerfect B L F hF hL hFF hb
  exact ⟨E, hE, N, fun l hl ↦ ⟨⟨f l hl⟩,
    Stacks.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := B.left.toRingedSpace)
      (f l hl) (F.obj _).property⟩⟩

end AlgebraicGeometry
