/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.PostnikovComparison
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.ProjectiveSchemes.Orlov.BoxHomVanishing

/-!
# The Postnikov systems of a resolution of the diagonal of a proper scheme

Let `k` be a field, `X` a proper `k`-scheme, `Y` a `k`-scheme, `⋯ → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀ → 𝒪_Δ → 0` a
resolution of the diagonal by external products of finite locally free modules and
`F : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` a `k`-linear exact fully faithful functor. This file constructs the
Postnikov systems `M₀, M₁, …` of the complex `⋯ → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀` in `D(𝒪_{X ×_k X})` and
`K₀, K₁, …` of the complex `⋯ → ℰ₁ ⊠ F(𝒢₁) → ℰ₀ ⊠ F(𝒢₀)` in `D(𝒪_{X ×_k Y})`. They exist because the
terms of the two complexes have no negative `Ext` between each other. The object `Mₙ[n]` is an
extension of `𝒪_Δ[0]` by an object concentrated in degree `-n`.

AxiomMath's `AlgebraicGeometry.DiagonalResolution.origPostnikov` and
`AlgebraicGeometry.DiagonalResolution.imgPostnikov` are the case of a smooth `X`; the constructions
are the same. The two complexes are AxiomMath's `AlgebraicGeometry.DiagonalResolution.origTerm` and
`AlgebraicGeometry.transformedTerm`.

## Main definitions

* `AlgebraicGeometry.DiagonalResolution.boxPostnikov`: the system `M₀, M₁, …`.
* `AlgebraicGeometry.DiagonalResolution.transformedPostnikov`: the system `K₀, K₁, …`.

## Main results

* `AlgebraicGeometry.DiagonalResolution.hom_shift_transformedTerm_eq_zero`: the vanishing of the
  negative `Ext` between the terms.
* `AlgebraicGeometry.DiagonalResolution.exists_distTriang_boxPostnikov`: the extension `Mₙ[n]`.

## References

* [Bal09, Section 7]
* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry.DiagonalResolution

variable {k : Type u} [Field k] {A : Over (Spec (.of k))} (R : DiagonalResolution A.hom)

/-! ### The terms are the external tensor products in degree zero -/

/-- **The pure maps of the derived and of the module pairing correspond**: for every tensor `t`,
`κ(t) ≫ h = h ≫ κ_mod(t)[0]` with `h : ℰ[0] ⊠ 𝒢[0] ⟶ (ℰ ⊠ 𝒢)[0]` the comparison. -/
theorem transformedBoxPairing_κ_comp_boxSingleHom (i j : ℕ)
    (t : letI := modulesLinear k A; (R.left i ⟶ R.left j) ⊗[k] (R.right i ⟶ R.right j)) :
    letI := modulesLinear k A
    letI : Linear k (pullback A.hom A.hom).Modules := modulesLinear k (overPullback k A A)
    letI : Linear k (pullback A.hom A.hom).Modules := modulesLinear k (externalTensorOver k A A)
    (transformedBoxPairing A A R (𝟭 _) R.isPerfect_single_right (id_linear (A := A))).κ i j t ≫
        boxSingleHom A.hom A.hom (R.left j) (R.right j) =
      boxSingleHom A.hom A.hom (R.left i) (R.right i) ≫
        (DerivedCategory.singleFunctor _ 0).map ((moduleBoxPairing A R).κ i j t) := by
  let := modulesLinear k A
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    have e₁ := by
      let : Linear k (pullback A.hom A.hom).Modules := modulesLinear k (overPullback k A A)
      exact (transformedBoxPairing A A R (𝟭 _) R.isPerfect_single_right
        (id_linear (A := A))).κ_tmul i j a b
    have e₂ := by
      let : Linear k (pullback A.hom A.hom).Modules := modulesLinear k (externalTensorOver k A A)
      exact (moduleBoxPairing A R).κ_tmul i j a b
    rw [e₁, e₂]
    exact boxSingleHom_naturality A.hom A.hom a b
  | add t t' ht ht' =>
    rw [map_add, map_add, Preadditive.add_comp, ht, ht', Functor.map_add, Preadditive.comp_add]

/-- The comparison `ℰᵢ[0] ⊠ 𝒢ᵢ[0] ⟶ (ℰᵢ ⊠ 𝒢ᵢ)[0]` is an isomorphism. -/
theorem isIso_boxSingleHom_term (i : ℕ) :
    IsIso (boxSingleHom A.hom A.hom (R.left i) (R.right i)) :=
  isIso_boxSingleHom A.hom A.hom _ _ (R.right_finiteLocallyFree i)

/-- The terms of `(ℰᵢ ⊠ 𝒢ᵢ)` have cohomology only in degree zero. -/
theorem isZero_homology_origTerm_of_ne_zero (n : ℕ) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj (R.origTerm n)) := by
  have := R.isIso_boxSingleHom_term n
  have hz : IsZero ((DerivedCategory.homologyFunctor (pullback A.hom A.hom).Modules i).obj
      ((DerivedCategory.singleFunctor _ 0).obj (R.boxTerm n))) := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact DerivedCategory.isZero_of_isGE _ 0 i h
    · exact DerivedCategory.isZero_of_isLE _ 0 i h
  exact hz.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso
    (asIso (boxSingleHom A.hom A.hom (R.left n) (R.right n))))

/-- `H⁰` of a term of `(ℰᵢ ⊠ 𝒢ᵢ)` is the corresponding external tensor product. -/
def homologyZeroOrigTermIso (n : ℕ) :
    (DerivedCategory.homologyFunctor _ 0).obj (R.origTerm n) ≅ R.boxTerm n :=
  haveI := R.isIso_boxSingleHom_term n
  (DerivedCategory.homologyFunctor _ 0).mapIso
      (asIso (boxSingleHom A.hom A.hom (R.left n) (R.right n))) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _

variable [IsProper A.hom]

/-- **The differentials of `(ℰᵢ ⊠ 𝒢ᵢ)` are those of the resolution, in degree zero.** -/
theorem boxSingleHom_comp_boxDifferential (i : ℕ) :
    R.origDiff i ≫ boxSingleHom A.hom A.hom (R.left i) (R.right i) =
      boxSingleHom A.hom A.hom (R.left (i + 1)) (R.right (i + 1)) ≫
        (DerivedCategory.singleFunctor _ 0).map (R.boxDifferential i) := by
  have h := R.transformedBoxPairing_κ_comp_boxSingleHom (i + 1) i (resolutionTensor A R i)
  rw [moduleBoxPairing_κ_resolutionTensor] at h
  exact h

/-- The isomorphisms `homologyZeroOrigTermIso` identify `H⁰` of the differentials of the complex
`(ℰᵢ ⊠ 𝒢ᵢ)` with the differentials of the resolution. -/
theorem homologyZeroOrigTermIso_comm (n : ℕ) :
    (DerivedCategory.homologyFunctor _ 0).map (R.origDiff n) ≫ (R.homologyZeroOrigTermIso n).hom =
      (R.homologyZeroOrigTermIso (n + 1)).hom ≫ R.boxDifferential n := by
  have h₁ := congrArg (DerivedCategory.homologyFunctor (pullback A.hom A.hom).Modules 0).map
    (R.boxSingleHom_comp_boxDifferential n)
  rw [Functor.map_comp, Functor.map_comp] at h₁
  have h₂ := (DerivedCategory.singleFunctorCompHomologyFunctorIso
    (pullback A.hom A.hom).Modules 0).hom.naturality (R.boxDifferential n)
  dsimp only [homologyZeroOrigTermIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.app_hom]
  rw [← Category.assoc, h₁, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) h₂

/-- The complex of the `H⁰` of the terms of `(ℰᵢ ⊠ 𝒢ᵢ)` is exact in positive degrees. -/
theorem exact_homologyZero_origDiff (n : ℕ) :
    (ShortComplex.mk ((DerivedCategory.homologyFunctor _ 0).map (R.origDiff (n + 1)))
      ((DerivedCategory.homologyFunctor _ 0).map (R.origDiff n))
      (Triangulated.homologyMap_comp_eq_zero (fun n ↦ transformedDifferential_comp A A R (𝟭 _)
        R.isPerfect_single_right (id_linear (A := A)) n) n)).Exact := by
  let φ : ShortComplex.mk ((DerivedCategory.homologyFunctor _ 0).map (R.origDiff (n + 1)))
      ((DerivedCategory.homologyFunctor _ 0).map (R.origDiff n))
      (Triangulated.homologyMap_comp_eq_zero (fun n ↦ transformedDifferential_comp A A R (𝟭 _)
        R.isPerfect_single_right (id_linear (A := A)) n) n) ⟶
      ShortComplex.mk (R.boxDifferential (n + 1)) (R.boxDifferential n)
        (R.boxDifferential_comp n) :=
    { τ₁ := (R.homologyZeroOrigTermIso (n + 1 + 1)).hom,
      τ₂ := (R.homologyZeroOrigTermIso (n + 1)).hom,
      τ₃ := (R.homologyZeroOrigTermIso n).hom
      comm₁₂ := (R.homologyZeroOrigTermIso_comm (n + 1)).symm
      comm₂₃ := (R.homologyZeroOrigTermIso_comm n).symm }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (R.exact_boxDifferential n)

/-- The augmentation `H⁰(ℰ₀ ⊠ 𝒢₀) ⟶ 𝒪_Δ`. -/
def homologyZeroAugmentation :
    (DerivedCategory.homologyFunctor _ 0).obj (R.origTerm 0) ⟶ diagonalModule (A := A) :=
  (R.homologyZeroOrigTermIso 0).hom ≫ (R.termIso 0).inv ≫ R.complex.d 1 0 ≫ R.zeroIso.hom

/-- The augmentation `H⁰(ℰ₀ ⊠ 𝒢₀) ⟶ 𝒪_Δ` is an epimorphism. -/
instance : Epi R.homologyZeroAugmentation := by
  have h := R.epi_augmentation
  have e : R.homologyZeroAugmentation =
      (R.homologyZeroOrigTermIso 0).hom ≫ (R.termIso 0).inv ≫ R.augmentation := rfl
  rw [e]
  exact epi_comp' inferInstance (epi_comp' inferInstance h)

/-- The composite `H⁰(ℰ₁ ⊠ 𝒢₁) ⟶ H⁰(ℰ₀ ⊠ 𝒢₀) ⟶ 𝒪_Δ` vanishes. -/
theorem homologyZero_origDiff_comp_augmentation :
    (DerivedCategory.homologyFunctor _ 0).map (R.origDiff 0) ≫ R.homologyZeroAugmentation = 0 := by
  rw [homologyZeroAugmentation, reassoc_of% (R.homologyZeroOrigTermIso_comm 0), boxDifferential]
  simp

/-- The sequence `H⁰(ℰ₁ ⊠ 𝒢₁) ⟶ H⁰(ℰ₀ ⊠ 𝒢₀) ⟶ 𝒪_Δ` is exact. -/
theorem exact_homologyZeroAugmentation :
    (ShortComplex.mk _ _ R.homologyZero_origDiff_comp_augmentation).Exact := by
  have h := (R.complex.exactAt_iff' 2 1 0 (by simp) (by simp)).1 (R.acyclic 1)
  let φ : ShortComplex.mk _ _ R.homologyZero_origDiff_comp_augmentation ⟶
      ShortComplex.mk (R.complex.d 2 1) (R.complex.d 1 0) (R.complex.d_comp_d _ _ _) :=
    { τ₁ := (R.homologyZeroOrigTermIso 1).hom ≫ (R.termIso 1).inv,
      τ₂ := (R.homologyZeroOrigTermIso 0).hom ≫ (R.termIso 0).inv,
      τ₃ := R.zeroIso.inv
      comm₁₂ := by
        dsimp
        rw [reassoc_of% (R.homologyZeroOrigTermIso_comm 0), boxDifferential]
        simp
      comm₂₃ := by simp [homologyZeroAugmentation] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 h

/-! ### The Postnikov systems -/

section Postnikov

variable (B : Over (Spec (.of k)))
  (F : PerfectDerivedCategory A.left ⥤ PerfectDerivedCategory B.left) [F.CommShift ℤ]
  [F.IsTriangulated]

omit [IsProper A.hom] in
/-- For `F` fully faithful, the objects `F(𝒢ᵢ)` have no negative `Ext` between each other. -/
theorem subsingleton_hom_shift_imageOfRight (hFF : F.FullyFaithful) (i j : ℕ) (s : ℤ) (hs : 0 < s) :
    Subsingleton ((imageOfRight A B R F R.isPerfect_single_right i)⟦s⟧ ⟶
      imageOfRight A B R F R.isPerfect_single_right j) := by
  suffices key : ∀ c : (imageOfRight A B R F R.isPerfect_single_right i)⟦s⟧ ⟶
      imageOfRight A B R F R.isPerfect_single_right j, c = 0 from
    ⟨fun a b ↦ (key a).trans (key b).symm⟩
  exact hom_shift_obj_eq_zero_of_fullyFaithful F hFF
    (rightPerfect A R R.isPerfect_single_right i) (rightPerfect A R R.isPerfect_single_right j)
    (inferInstanceAs (((DerivedCategory.singleFunctor A.left.Modules 0).obj (R.right i)).IsLE 0))
    (inferInstanceAs (((DerivedCategory.singleFunctor A.left.Modules 0).obj (R.right j)).IsGE 0))
    s hs

/-- **The terms `ℰᵢ ⊠ F(𝒢ᵢ)` have no negative `Ext` between each other**, for `F` fully faithful.
AxiomMath's `AlgebraicGeometry.DiagonalResolution.imgTerm_hom_shift_eq_zero` is the case of a
smooth `X`. -/
theorem hom_shift_transformedTerm_eq_zero (hFF : F.FullyFaithful) (i j t : ℕ) (ht : 0 < t)
    (φ : (AlgebraicGeometry.transformedTerm A B R F R.isPerfect_single_right i)⟦(t : ℤ)⟧ ⟶
      AlgebraicGeometry.transformedTerm A B R F R.isPerfect_single_right j) : φ = 0 :=
  @Subsingleton.elim _ (subsingleton_hom_shift_derivedBox_of_isProper A.hom B.hom (R.left i)
    (R.left j) (R.left_finiteLocallyFree i) (R.left_finiteLocallyFree j)
    (imageOfRight A B R F R.isPerfect_single_right i)
    (imageOfRight A B R F R.isPerfect_single_right j)
    (isQCohAll_of_isPerfect (F.obj (rightPerfect A R R.isPerfect_single_right j)).property)
    (R.subsingleton_hom_shift_imageOfRight B F hFF i j) (t : ℤ) (by lia)) _ _

/-- **The Postnikov system `M₀, M₁, …` of the complex `⋯ → ℰ₁ ⊠ 𝒢₁ → ℰ₀ ⊠ 𝒢₀`** on a proper
`k`-scheme. -/
def boxPostnikov : Triangulated.SequentialPostnikovSystem R.origTerm R.origDiff :=
  Classical.choice (Triangulated.nonempty_sequentialPostnikovSystem _ _
    (fun n ↦ transformedDifferential_comp A A R (𝟭 _) R.isPerfect_single_right
      (id_linear (A := A)) n)
    (R.hom_shift_transformedTerm_eq_zero A (𝟭 _) (Functor.FullyFaithful.id _)))

/-- **`Mₙ[n]` is an extension of `𝒪_Δ[0]` by an object concentrated in degree `-n`.** -/
theorem exists_distTriang_boxPostnikov (n : ℕ) (hn : 1 ≤ n) :
    ∃ T : Pretriangulated.Triangle (DerivedCategory (pullback A.hom A.hom).Modules),
      T ∈ distTriang _ ∧ Nonempty (T.obj₂ ≅ (R.boxPostnikov.obj n)⟦(n : ℤ)⟧) ∧
        T.obj₁.IsLE (-(n : ℤ)) ∧ T.obj₁.IsGE (-(n : ℤ)) ∧
        Nonempty (T.obj₃ ≅ (DerivedCategory.singleFunctor _ 0).obj (diagonalModule (A := A))) :=
  R.boxPostnikov.exists_distTriang_shift_obj R.isZero_homology_origTerm_of_ne_zero
    (fun n ↦ transformedDifferential_comp A A R (𝟭 _) R.isPerfect_single_right
      (id_linear (A := A)) n) R.exact_homologyZero_origDiff R.homologyZeroAugmentation
    R.homologyZero_origDiff_comp_augmentation R.exact_homologyZeroAugmentation n hn

/-- **The Postnikov system `K₀, K₁, …` of the complex `⋯ → ℰ₁ ⊠ F(𝒢₁) → ℰ₀ ⊠ F(𝒢₀)`** for a
`k`-linear fully faithful functor `F` on the perfect complexes of a proper `k`-scheme. -/
def transformedPostnikov
    (hF : letI := modulesLinear k A; letI := modulesLinear k B; F.Linear k)
    (hFF : F.FullyFaithful) :
    Triangulated.SequentialPostnikovSystem
      (AlgebraicGeometry.transformedTerm A B R F R.isPerfect_single_right)
      (AlgebraicGeometry.transformedDifferential A B R F R.isPerfect_single_right hF) :=
  Classical.choice (Triangulated.nonempty_sequentialPostnikovSystem _ _
    (fun n ↦ transformedDifferential_comp A B R F R.isPerfect_single_right hF n)
    (R.hom_shift_transformedTerm_eq_zero B F hFF))

end Postnikov

end AlgebraicGeometry.DiagonalResolution
