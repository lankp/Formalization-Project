/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoherentModuleDegreeZero
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DirectImageInDerivedCategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DerivedTensorSymmetry
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.DiagonalTransform
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.SiblingFunctors.InclusionTriangulated
public import Preliminaries.CohomologyOfSheaves.MoreMorphisms.PseudoCoherentThree.DerivedChowFourierMukai
public import SchemeTheory.CohomologyOfSchemes.Coherent.NoetherianCoherent
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.SectionGraphClosure
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.Orlov.FunctorBoxTransform
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.Orlov.ResolutionPostnikov
public import TriangulatedCategories.SequentialPostnikovComparison

/-!
# The transforms of the two Postnikov systems of a resolution of the diagonal

Let `k` be a field, `X` a proper `k`-scheme with structure morphism `f`, `Y` a `k`-scheme,
`⋯ → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀ → 𝒪_Δ → 0` a resolution of the diagonal by external products of finite
locally free modules and `F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` a `k`-linear exact fully faithful functor.
Let `Mₙ` and `Kₙ` be the objects of the Postnikov systems of the complexes `(ℰᵢ ⊠ 𝒢ᵢ)` and
`(ℰᵢ ⊠ F(𝒢ᵢ))`. For a perfect complex `K` on `X` write `Ψ'` and `Ψ` for the functors
`N ↦ R pr_{2,*}(L pr_1^*K ⊗ N)` on `D(𝒪_{X ×_k X})` and `D(𝒪_{X ×_k Y})`.

If `Rf_*(K ⊗ ℰₙ)` is a finite sum of copies of `𝒪_{Spec k}[0]` for `n ≤ m`, then
`F(Ψ'(Mₘ[m])) ≅ Ψ(Kₘ[m])`, compatibly with the maps from `F(Ψ'(ℰ₀ ⊠ 𝒢₀)) ≅ Ψ(ℰ₀ ⊠ F(𝒢₀))`.
AxiomMath's `AlgebraicGeometry.DiagonalResolution.nonempty_sequence_iso` is the comparison of the
infinite systems for a smooth `X` and a sheaf `K` with support at a point.

## Main definitions

* `AlgebraicGeometry.perfectKernelTransform`: the functor `Ψ'` on perfect complexes.
* `AlgebraicGeometry.DiagonalResolution.perfectBoxPostnikov`: the system `M₀, M₁, …` in the category
  of perfect complexes.

## Main results

* `AlgebraicGeometry.DiagonalResolution.exists_iso_transformedPostnikov`: the comparison.

## References

* [Bal09, Lemma 7.7]
* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry

section Transform

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} [IsProper A.hom]

/-- **The functor `Ψ' : N ↦ R pr_{2,*}(L pr_1^*K ⊗ N)` on perfect complexes** on `X ×_k X`, for a
perfect complex `K` on a proper `k`-scheme `X`. -/
def perfectKernelTransform (K : PerfectDerivedCategory A.left) :
    PerfectDerivedCategory (pullback A.hom A.hom) ⥤ PerfectDerivedCategory A.left :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ kernelIntegralTransform A.hom A.hom K.obj)
    (fun N ↦ by
      have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
      have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
      have : IsNoetherian A.left := ⟨⟩
      exact isPerfect_dpush_of_perfect_of_isProper (pullback.snd A.hom A.hom) _ (isPerfect_dtenR _ _
        (RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback.{u} _ _ K.property) N.property))

instance (K : PerfectDerivedCategory A.left) : (perfectKernelTransform K).CommShift ℤ :=
  inferInstanceAs ((ObjectProperty.lift _ (ObjectProperty.ι _ ⋙
    kernelIntegralTransform A.hom A.hom K.obj) _).CommShift ℤ)

instance (K : PerfectDerivedCategory A.left) : (perfectKernelTransform K).IsTriangulated :=
  inferInstanceAs ((ObjectProperty.lift _ (ObjectProperty.ι _ ⋙
    kernelIntegralTransform A.hom A.hom K.obj) _).IsTriangulated)

/-- The functor `perfectKernelTransform K` is natural in `K`. -/
def perfectKernelTransformMap {K K' : PerfectDerivedCategory A.left} (a : K ⟶ K') :
    perfectKernelTransform K ⟶ perfectKernelTransform K' where
  app N := ObjectProperty.homMk ((kernelIntegralTransformMap A.hom A.hom a.hom).app N.obj)
  naturality N N' φ := by
    ext
    exact (kernelIntegralTransformMap A.hom A.hom a.hom).naturality φ.hom

end Transform

namespace DiagonalResolution

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} (R : DiagonalResolution A.hom)

/-- The perfect complex `ℰₙ[0]` on `X`.  An abbreviation, so that its box product with `𝒢ₙ[0]` is
the term `R.origTerm n` of the system `R.boxPostnikov`. -/
abbrev leftPerfect (n : ℕ) : PerfectDerivedCategory A.left :=
  ⟨(DerivedCategory.singleFunctor A.left.Modules 0).obj (R.left n),
    isPerfect_singleFunctor_of_isFiniteLocallyFree A.left (R.left n) (R.left_finiteLocallyFree n)⟩

variable [IsProper A.hom] (K : PerfectDerivedCategory A.left)

/-- The perfect complex `Ψ'(ℰₙ ⊠ 𝒢ₙ)`.  An abbreviation, so that a morphism of the values of
`kernelIntegralTransform` is a morphism of these complexes, and sums of such morphisms are found. -/
abbrev transformPerfect (n : ℕ) : PerfectDerivedCategory A.left :=
  perfectBoxTransform K (R.leftPerfect n) (rightPerfect A R R.isPerfect_single_right n)

/-- **The Postnikov system `M₀, M₁, …`** in the category of perfect complexes on `X ×_k X`. -/
def perfectBoxPostnikov : Triangulated.SequentialPostnikovSystem
    (fun n ↦ (⟨R.origTerm n, R.isPerfect_origTerm n⟩ :
      PerfectDerivedCategory (pullback A.hom A.hom)))
    (fun n ↦ ObjectProperty.homMk (R.origDiff n)) :=
  R.boxPostnikov.lift
    (fun N : DerivedCategory (pullback A.hom A.hom).Modules ↦
      IsPerfect (X := (pullback A.hom A.hom).toRingedSpace) N) R.isPerfect_origTerm
    (R.boxPostnikov.prop_obj (fun N : DerivedCategory (pullback A.hom A.hom).Modules ↦
      IsPerfect (X := (pullback A.hom A.hom).toRingedSpace) N)
      (fun e h ↦ DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso
        (X := (pullback A.hom A.hom).toRingedSpace) e h) R.isPerfect_origTerm)

/-- If `Rf_*(K ⊗ ℰₙ)` lies in degrees `≥ 0`, then so does `Ψ'(ℰₙ ⊠ 𝒢ₙ)`. -/
theorem isGE_transformPerfect (n : ℕ) (h : (pushforwardTensor K (R.leftPerfect n)).obj.IsGE 0) :
    (R.transformPerfect K n).obj.IsGE 0 := by
  have hV := DCAG.Cohomology.DerivedInternalHomPullback.isGE_derivedPullback_obj_of_isFlat
    A.hom.toLRSHom.toShHom (DCAG.Cohomology.PseudoCoherence.FlatDescent.isFlat_toShHom A.hom)
    (pushforwardTensor K (R.leftPerfect n)).obj 0 h
  have h' : ((perfectTwist A.hom (pushforwardTensor K (R.leftPerfect n))).obj
      (rightPerfect A R R.isPerfect_single_right n)).obj.IsGE 0 :=
    isGE_dtenR_single_of_isFlat _ hV (R.right n)
      (AlgebraicGeometry.SheafOfModules.isFlat_of_isFiniteLocallyFree _
        (R.right_finiteLocallyFree n))
  exact DerivedCategory.TStructure.t.isGE_of_iso (boxTransformIso K (R.leftPerfect n) A _) 0

/-- If `Rf_*(K ⊗ ℰₙ)` lies in degrees `≤ 0`, then so does `Ψ'(ℰₙ ⊠ 𝒢ₙ)`. -/
theorem isLE_transformPerfect (n : ℕ) (h : (pushforwardTensor K (R.leftPerfect n)).obj.IsLE 0) :
    (R.transformPerfect K n).obj.IsLE 0 := by
  have hV := DCAG.Cohomology.DerivedInternalHomPullback.isLE_derivedPullback_obj_of_isFlat
    A.hom.toLRSHom.toShHom (DCAG.Cohomology.PseudoCoherence.FlatDescent.isFlat_toShHom A.hom)
    (pushforwardTensor K (R.leftPerfect n)).obj 0 h
  have h' : ((perfectTwist A.hom (pushforwardTensor K (R.leftPerfect n))).obj
      (rightPerfect A R R.isPerfect_single_right n)).obj.IsLE (0 + 0) :=
    @DCAG.DerivedTensor.RingedSite.isLE_derivedTensorProductFunctor _ _ _
      A.left.toRingedSpace.sheaf _ _ _ _ _ _ _ _ 0 0 hV
      (inferInstanceAs (((DerivedCategory.singleFunctor A.left.Modules 0).obj (R.right n)).IsLE 0))
  rw [zero_add] at h'
  exact DerivedCategory.TStructure.t.isLE_of_iso (boxTransformIso K (R.leftPerfect n) A _) 0

variable (B : Over (Spec (.of k)))
  (F : PerfectDerivedCategory A.left ⥤ PerfectDerivedCategory B.left) [F.CommShift ℤ]
  [F.IsTriangulated] (hF : letI := modulesLinear k A; letI := modulesLinear k B; F.Linear k)

include hF in
/-- **The isomorphisms `F(Ψ'(ℰₙ ⊠ 𝒢ₙ)) ≅ Ψ(ℰₙ ⊠ F(𝒢ₙ))` are compatible with the differentials** of
the two complexes, read as the images of one tensor in `Hom(ℰₙ₊₁, ℰₙ) ⊗ Hom(𝒢ₙ₊₁, 𝒢ₙ)`. -/
theorem functorBoxTransformIso_kappa (n : ℕ) {r r' : ℕ}
    (e : pushforwardTensor K (R.leftPerfect (n + 1)) ≅
      ⨁ fun _ : Fin r ↦ perfectUnitSpecField (k := k))
    (e' : pushforwardTensor K (R.leftPerfect n) ≅
      ⨁ fun _ : Fin r' ↦ perfectUnitSpecField (k := k))
    (t : letI := modulesLinear k A;
      (R.left (n + 1) ⟶ R.left n) ⊗[k] (R.right (n + 1) ⟶ R.right n)) :
    letI := modulesLinear k A
    letI := modulesLinear k B
    letI : Linear k (pullback A.hom A.hom).Modules := modulesLinear k (overPullback k A A)
    letI : Linear k (pullback A.hom B.hom).Modules := modulesLinear k (overPullback k A B)
    (F.map (ObjectProperty.homMk ((kernelIntegralTransform A.hom A.hom K.obj).map
        ((transformedBoxPairing A A R (𝟭 _) R.isPerfect_single_right
          (id_linear (A := A))).κ (n + 1) n t)) :
        R.transformPerfect K (n + 1) ⟶ R.transformPerfect K n)).hom ≫
      (functorBoxTransformIso B F K (R.leftPerfect n)
        (rightPerfect A R R.isPerfect_single_right n) e').hom =
    (functorBoxTransformIso B F K (R.leftPerfect (n + 1))
        (rightPerfect A R R.isPerfect_single_right (n + 1)) e).hom ≫
      (kernelIntegralTransform A.hom B.hom K.obj).map
        ((transformedBoxPairing A B R F R.isPerfect_single_right hF).κ (n + 1) n t) := by
  let := modulesLinear k A
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    have e₁ := by
      let : Linear k (pullback A.hom A.hom).Modules := modulesLinear k (overPullback k A A)
      exact (transformedBoxPairing A A R (𝟭 _) R.isPerfect_single_right
        (id_linear (A := A))).κ_tmul (n + 1) n a b
    have e₂ := by
      let := modulesLinear k B
      let : Linear k (pullback A.hom B.hom).Modules := modulesLinear k (overPullback k A B)
      exact (transformedBoxPairing A B R F R.isPerfect_single_right hF).κ_tmul (n + 1) n a b
    rw [e₁, e₂]
    exact functorBoxTransformIso_naturality_box B F hF K
      (ObjectProperty.homMk ((DerivedCategory.singleFunctor A.left.Modules 0).map a) :
        R.leftPerfect (n + 1) ⟶ R.leftPerfect n)
      (ObjectProperty.homMk ((DerivedCategory.singleFunctor A.left.Modules 0).map b) :
        rightPerfect A R R.isPerfect_single_right (n + 1) ⟶
          rightPerfect A R R.isPerfect_single_right n) e e'
  | add t t' ht ht' =>
    have hadd : ∀ (x y : (kernelIntegralTransform A.hom A.hom K.obj).obj (R.origTerm (n + 1)) ⟶
          (kernelIntegralTransform A.hom A.hom K.obj).obj (R.origTerm n)),
        (ObjectProperty.homMk (x + y) :
          R.transformPerfect K (n + 1) ⟶ R.transformPerfect K n) =
        ObjectProperty.homMk x + ObjectProperty.homMk y := fun x y ↦ by ext; rfl
    rw [map_add, map_add, Functor.map_add, hadd, Functor.map_add, Functor.map_add]
    change ((F.map _).hom + (F.map _).hom) ≫ _ = _
    rw [Preadditive.add_comp, Preadditive.comp_add, ht, ht']

include hF in
/-- **Comparison of the `m`-th stages of the two Postnikov systems.** Let `F` be `k`-linear, exact
and fully faithful, and let `K` be a perfect complex on `X` such that, for `n ≤ m`, the complex
`Rf_*(K ⊗ ℰₙ)` is a finite sum of copies of `𝒪_{Spec k}[0]`. Then `F(Ψ'(Mₘ[m])) ≅ Ψ(Kₘ[m])`,
compatibly with the maps from `F(Ψ'(ℰ₀ ⊠ 𝒢₀)) ≅ Ψ(ℰ₀ ⊠ F(𝒢₀))`. -/
theorem exists_iso_transformedPostnikov (hFF : F.FullyFaithful) (m : ℕ)
    (r : ∀ n, n ≤ m → ℕ) (e : ∀ n hn, (pushforwardTensor K (R.leftPerfect n) ≅
      ⨁ fun _ : Fin (r n hn) ↦ perfectUnitSpecField (k := k)))
    (hLE : ∀ n, n ≤ m → (pushforwardTensor K (R.leftPerfect n)).obj.IsLE 0)
    (hGE : ∀ n, n ≤ m → (pushforwardTensor K (R.leftPerfect n)).obj.IsGE 0) :
    ∃ γ : (F.obj ((perfectKernelTransform K).obj ((R.perfectBoxPostnikov.obj m)⟦(m : ℤ)⟧))).obj ≅
        (kernelIntegralTransform A.hom B.hom K.obj).obj
          (((R.transformedPostnikov B F hF hFF).obj m)⟦(m : ℤ)⟧),
      (F.map ((perfectKernelTransform K).map (R.perfectBoxPostnikov.fromZero m))).hom ≫ γ.hom =
        (functorBoxTransformIso B F K (R.leftPerfect 0)
          (rightPerfect A R R.isPerfect_single_right 0) (e 0 m.zero_le)).hom ≫
          (kernelIntegralTransform A.hom B.hom K.obj).map
            ((R.transformedPostnikov B F hF hFF).fromZero m) := by
  let c (n : ℕ) (hn : n ≤ m) := functorBoxTransformIso B F K (R.leftPerfect n)
    (rightPerfect A R R.isPerfect_single_right n) (e n hn)
  refine Triangulated.SequentialPostnikovSystem.exists_iso_map_fromZero
    R.perfectBoxPostnikov (R.transformedPostnikov B F hF hFF)
    (perfectKernelTransform K ⋙ F ⋙ ObjectProperty.ι _)
    (kernelIntegralTransform A.hom B.hom K.obj) m c (fun n hn ↦ ?_) (fun i j hi hj t ht φ ↦ ?_)
  · exact R.functorBoxTransformIso_kappa K B F hF n _ _ (resolutionTensor A R n)
  · have h₀ := hom_shift_obj_eq_zero_of_fullyFaithful F hFF (R.transformPerfect K i)
      (R.transformPerfect K j) (R.isLE_transformPerfect K i (hLE i hi))
      (R.isGE_transformPerfect K j (hGE j hj)) t ht (φ ≫ (c j hj).inv)
    exact (cancel_mono (c j hj).inv).1 (h₀.trans zero_comp.symm)

end DiagonalResolution

end AlgebraicGeometry
