/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/Elementary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
public import Preliminaries.DerivedCategories.Functor
public import Preliminaries.HomologicalAlgebra.Idempotents.Countable

/-!
# Elementary results on triangulated categories

## Main results

* `CategoryTheory.Pretriangulated.isIso_biprod_desc_of_distTriang`: for a distinguished triangle
  `X ⟶ Y ⟶ Z ⟶ X⟦1⟧`, a right inverse of `Y ⟶ Z` gives an isomorphism `X ⊞ Z ≅ Y`.
* `CategoryTheory.Pretriangulated.isIdempotentComplete_of_hasCountableProducts_or_coproducts`: a
  pretriangulated category with countable products or with countable coproducts is idempotent
  complete.
* `shiftFunctor_preservesProductsCoproducts_and_productCoproductTriangle_distinguished`, in the
  namespace `CategoryTheory.Pretriangulated`: the shifts preserve products and coproducts, and
  products and coproducts of distinguished triangles are distinguished.
* `CategoryTheory.Functor.DeltaFunctorStructure.isCohomologicalDeltaFunctor_comp_shift`: the
  composite of a `δ`-functor and a homological functor is a cohomological `δ`-functor.
* `comp_middle_zero_of_endomorphisms`: if `(0, b, 0)` and `(0, b', 0)` are endomorphisms of a
  distinguished triangle, then `b ∘ b' = 0`.
* `retract_distinguished`: a retract of a distinguished triangle is distinguished.
* `splits_of_mor₃_eq_zero`: a distinguished triangle with zero connecting morphism splits.

## References

* [Stacks Project, Tag 014B](https://stacks.math.columbia.edu/tag/014B)
* [Stacks Project, Tag 05QP](https://stacks.math.columbia.edu/tag/05QP)
* [Stacks Project, Tag 05QR](https://stacks.math.columbia.edu/tag/05QR)
* [Stacks Project, Tag 05QT](https://stacks.math.columbia.edu/tag/05QT)
* [Stacks Project, Tag 05QW](https://stacks.math.columbia.edu/tag/05QW)
* [Stacks Project, Tag 05SQ](https://stacks.math.columbia.edu/tag/05SQ)
* [Stacks Project, Tag 05SR](https://stacks.math.columbia.edu/tag/05SR)
* [Stacks Project, Tag 0CRG](https://stacks.math.columbia.edu/tag/0CRG)
-/

@[expose] public section

universe w v v' u u'

open CategoryTheory Category Limits Preadditive Pretriangulated

add_to_stacks 05SQ CategoryTheory.Functor.map_distinguished_iff

namespace CategoryTheory.Pretriangulated

/-! ### Uniqueness of the cone on a morphism -/

add_to_stacks 014B "existence of a distinguished triangle on a morphism"
  CategoryTheory.Pretriangulated.distinguished_cocone_triangle
add_to_stacks 014B "uniqueness up to a (nonunique) isomorphism of triangles"
  CategoryTheory.Pretriangulated.exists_iso_of_arrow_iso

/-! ### Idempotent endomorphisms of a distinguished triangle -/

section Idempotent

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` be a distinguished triangle. If `X ⟶ Y ⟶ Y` is zero for `e` and
`Y ⟶ Y ⟶ Z` is zero for `e'`, then `e' ≫ e = 0`. -/
private lemma comp_eq_zero_of_mor₁_comp_eq_zero_of_comp_mor₂_eq_zero (T : Triangle C)
    (hT : T ∈ distTriang C) {e e' : T.obj₂ ⟶ T.obj₂} (he : T.mor₁ ≫ e = 0)
    (he' : e' ≫ T.mor₂ = 0) : e' ≫ e = 0 := by
  obtain ⟨β, hβ⟩ := Triangle.yoneda_exact₂ T hT e he
  obtain ⟨α, hα⟩ := Triangle.coyoneda_exact₂ T hT e' he'
  rw [hα, hβ, Category.assoc, ← Category.assoc T.mor₁,
    comp_distTriang_mor_zero₁₂ T hT, zero_comp, comp_zero]

end

end Idempotent

/-! ### A morphism is an isomorphism iff its cone vanishes -/

add_to_stacks 05QR "(1) ⟺ (2)"
  CategoryTheory.Pretriangulated.Triangle.distinguished_iff_of_isZero₃
add_to_stacks 05QR "(1) ⟺ (3)"
  CategoryTheory.Pretriangulated.Triangle.isZero₃_iff_isIso₁
add_to_stacks 05QR "(1) ⟹ (3)"
  CategoryTheory.Pretriangulated.Triangle.isZero₃_of_isIso₁

/-! ### A right inverse splits a distinguished triangle -/

section Split

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` be a distinguished triangle. A morphism `X ⊞ Z ⟶ Y` that is compatible
with the morphisms from `X` and to `Z` is an isomorphism. -/
private lemma isIso_of_comp_mor₂_eq_snd (T : Triangle C) (hT : T ∈ distTriang C)
    (φ : T.obj₁ ⊞ T.obj₃ ⟶ T.obj₂) (h₁ : biprod.inl ≫ φ = T.mor₁)
    (h₂ : φ ≫ T.mor₂ = biprod.snd) : IsIso φ :=
  have : IsSplitEpi T.mor₂ := IsSplitEpi.mk' ⟨biprod.inr ≫ φ, by simp [h₂]⟩
  isIso₂_of_isIso₁₃
    (Triangle.homMk (binaryBiproductTriangle T.obj₁ T.obj₃) T (𝟙 _) φ (𝟙 _)
      (by simpa [binaryBiproductTriangle] using h₁)
      (by simp [binaryBiproductTriangle, h₂])
      (by simp [binaryBiproductTriangle, T.mor₃_eq_zero_of_epi₂ hT inferInstance]))
    (binaryBiproductTriangle_distinguished _ _) hT (IsIso.id _) (IsIso.id _)

/-- Let `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` be a distinguished triangle and let `s` be a right inverse of `Y ⟶ Z`.
Then the morphism `X ⊞ Z ⟶ Y` given by `X ⟶ Y` and `s` is an isomorphism. -/
@[stacks 05QT "(2): for any right inverse `s` of `g`, the map `f ⊕ s : X ⊕ Z ⟶ Y` is an
  isomorphism."]
theorem isIso_biprod_desc_of_distTriang (T : Triangle C) (hT : T ∈ distTriang C)
    (s : T.obj₃ ⟶ T.obj₂) (hs : s ≫ T.mor₂ = 𝟙 T.obj₃) :
    IsIso (biprod.desc T.mor₁ s) :=
  isIso_of_comp_mor₂_eq_snd T hT _ (by simp)
    (by ext <;> simp [hs, comp_distTriang_mor_zero₁₂ _ hT])

end Split

add_to_stacks 05QT "(3): for any objects `X'`, `Z'` the triangle
  `(X', X' ⊕ Z', Z', (1, 0), (0, 1), 0)` is distinguished."
  CategoryTheory.Pretriangulated.binaryBiproductTriangle_distinguished

/-! ### Countable (co)products make a pretriangulated category Karoubian -/

section Karoubian

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- A split epimorphism in a pretriangulated category has a kernel. -/
private lemma hasKernel_of_isSplitEpi {X Y : C} (f : X ⟶ Y) [IsSplitEpi f] : HasKernel f := by
  obtain ⟨W, i, h, hT⟩ := distinguished_cocone_triangle₁ f
  have hif : i ≫ f = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hh : h = 0 := by simpa using section_ f ≫= comp_distTriang_mor_zero₂₃ _ hT
  have : Mono i := (Triangle.mor₃_eq_zero_iff_mono₁ _ hT).1 hh
  have fac : ∀ {W' : C} (g' : W' ⟶ X), g' ≫ f = 0 → ∃ m : W' ⟶ W, g' = m ≫ i :=
    fun g' hg' ↦ Triangle.coyoneda_exact₂ _ hT g' hg'
  exact HasLimit.mk ⟨KernelFork.ofι i hif, KernelFork.IsLimit.ofι i hif
    (fun {_} g' hg' ↦ (fac g' hg').choose)
    (fun {_} g' hg' ↦ (fac g' hg').choose_spec.symm)
    (fun {_} g' hg' m hm ↦ (cancel_mono i).1 (by rw [hm]; exact (fac g' hg').choose_spec))⟩

/-- A split monomorphism in a pretriangulated category has a cokernel. -/
private lemma hasCokernel_of_isSplitMono {X Y : C} (f : X ⟶ Y) [IsSplitMono f] :
    HasCokernel f := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hh : h = 0 := by
    have h₀ : h ≫ (CategoryTheory.shiftFunctor C 1).map f = 0 :=
      comp_distTriang_mor_zero₃₁ _ hT
    calc h = h ≫ (CategoryTheory.shiftFunctor C 1).map (f ≫ retraction f) := by simp
      _ = 0 := by rw [Functor.map_comp, ← Category.assoc, h₀, zero_comp]
  have : Epi g := (Triangle.mor₃_eq_zero_iff_epi₂ _ hT).1 hh
  have fac : ∀ {Z' : C} (g' : Y ⟶ Z'), f ≫ g' = 0 → ∃ m : Z ⟶ Z', g' = g ≫ m :=
    fun g' hg' ↦ Triangle.yoneda_exact₂ _ hT g' hg'
  exact HasColimit.mk ⟨CokernelCofork.ofπ g hfg, CokernelCofork.IsColimit.ofπ g hfg
    (fun {_} g' hg' ↦ (fac g' hg').choose)
    (fun {_} g' hg' ↦ (fac g' hg').choose_spec.symm)
    (fun {_} g' hg' m hm ↦ (cancel_epi g).1 (by rw [hm]; exact (fac g' hg').choose_spec))⟩

end

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- A pretriangulated category in which every object has a countable power is idempotent complete,
and so is one in which every object has a countable copower. -/
@[stacks 05QW]
theorem isIdempotentComplete_of_hasCountableProducts_or_coproducts :
    (∀ [∀ Z : C, HasProduct fun _ : ℕ ↦ Z], IsIdempotentComplete C) ∧
      (∀ [∀ Z : C, HasCoproduct fun _ : ℕ ↦ Z], IsIdempotentComplete C) := by
  refine ⟨?_, ?_⟩
  · intro _
    exact isIdempotentComplete_of_hasCountableProducts fun f _ ↦ hasKernel_of_isSplitEpi f
  · intro _
    exact isIdempotentComplete_of_hasCountableCoproducts fun f _ ↦ hasCokernel_of_isSplitMono f

end Karoubian

/-! ### Products and coproducts of distinguished triangles -/

section Products

section

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

/-- The object `(∐ X)⟦n⟧` is a coproduct of the objects `(X i)⟦n⟧`. -/
private noncomputable def isColimitCofanShift {I : Type w} (X : I → C) [HasCoproduct X] (n : ℤ) :
    IsColimit (Cofan.mk ((∐ X)⟦n⟧) fun i ↦ (Sigma.ι X i)⟦n⟧') :=
  isColimitOfHasCoproductOfPreservesColimit (CategoryTheory.shiftFunctor C n) X

/-- Morphisms `(X i)⟦n⟧ ⟶ A` extend to a morphism `(∐ X)⟦n⟧ ⟶ A`. -/
private lemma exists_shift_desc {I : Type w} (X : I → C) [HasCoproduct X] (n : ℤ) {A : C}
    (β : ∀ i, (X i)⟦n⟧ ⟶ A) : ∃ d : (∐ X)⟦n⟧ ⟶ A, ∀ i, (Sigma.ι X i)⟦n⟧' ≫ d = β i :=
  ⟨Cofan.IsColimit.desc (isColimitCofanShift X n) β,
    fun i ↦ Cofan.IsColimit.fac (isColimitCofanShift X n) β i⟩

/-- Two morphisms `(∐ X)⟦n⟧ ⟶ A` that agree on the `(X i)⟦n⟧` are equal. -/
private lemma shift_sigma_hom_ext {I : Type w} (X : I → C) [HasCoproduct X] (n : ℤ) {A : C}
    {u v : (∐ X)⟦n⟧ ⟶ A} (h : ∀ i, (Sigma.ι X i)⟦n⟧' ≫ u = (Sigma.ι X i)⟦n⟧' ≫ v) : u = v :=
  Cofan.IsColimit.hom_ext (isColimitCofanShift X n) u v h

end

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` be a distinguished triangle. A morphism `X⟦1⟧ ⟶ A` whose composite with
`Z ⟶ X⟦1⟧` is zero factors through `X⟦1⟧ ⟶ Y⟦1⟧`. -/
private lemma yoneda_exact₁' (T : Triangle C) (hT : T ∈ distTriang C) {A : C}
    (f : T.obj₁⟦(1 : ℤ)⟧ ⟶ A) (hf : T.mor₃ ≫ f = 0) :
    ∃ g : T.obj₂⟦(1 : ℤ)⟧ ⟶ A, f = T.mor₁⟦(1 : ℤ)⟧' ≫ g := by
  obtain ⟨g₀, hg₀⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) f hf
  obtain ⟨g, hg⟩ : ∃ g : T.obj₂⟦(1 : ℤ)⟧ ⟶ A, f = (-(T.mor₁⟦(1 : ℤ)⟧')) ≫ g := ⟨g₀, hg₀⟩
  exact ⟨-g, by rw [hg, Preadditive.neg_comp, Preadditive.comp_neg]⟩

/-- Let `T` be a triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` such that `X ⟶ Y ⟶ Z` is zero and `Hom(-, A)` is exact
at `Z` and `X⟦1⟧`, and let `ψ` be a morphism from `T` to a distinguished triangle that is the
identity on `X` and `Y`. Then `T` is distinguished. -/
lemma distinguished_of_yoneda_exact (T : Triangle C) {Z : C} {g : T.obj₂ ⟶ Z}
    {h : Z ⟶ T.obj₁⟦(1 : ℤ)⟧} (hT' : Triangle.mk T.mor₁ g h ∈ distTriang C) (ψ : T.obj₃ ⟶ Z)
    (h₂ : T.mor₂ ≫ ψ = g) (h₃ : ψ ≫ h = T.mor₃) (h₁₂ : T.mor₁ ≫ T.mor₂ = 0)
    (ex₃ : ∀ {A : C} (u : T.obj₃ ⟶ A), T.mor₂ ≫ u = 0 → ∃ v, u = T.mor₃ ≫ v)
    (ex₁ : ∀ {A : C} (v : T.obj₁⟦(1 : ℤ)⟧ ⟶ A), T.mor₃ ≫ v = 0 →
      ∃ w, v = T.mor₁⟦(1 : ℤ)⟧' ≫ w) : T ∈ distTriang C := by
  have h₃₁ : h ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT'
  have : Epi ψ := Preadditive.epi_of_cancel_zero _ fun u hu ↦ by
    obtain ⟨v, hv : u = h ≫ v⟩ := Triangle.yoneda_exact₃ _ hT' u
      (by change g ≫ u = 0; rw [← h₂, Category.assoc, hu, comp_zero])
    obtain ⟨w, rfl⟩ := ex₁ v (by rw [← h₃, Category.assoc, ← hv, hu])
    rw [hv, reassoc_of% h₃₁, zero_comp]
  obtain ⟨a : Z ⟶ T.obj₃, ha : T.mor₂ = g ≫ a⟩ := Triangle.yoneda_exact₂ _ hT' T.mor₂ h₁₂
  obtain ⟨e, he⟩ := ex₃ (𝟙 _ - ψ ≫ a) (by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, h₂, ← ha, sub_self])
  have : IsSplitMono ψ := IsSplitMono.mk' ⟨a + h ≫ e, by
    rw [Preadditive.comp_add, ← Category.assoc ψ h, h₃, ← he, add_sub_cancel]⟩
  have := isIso_of_epi_of_isSplitMono ψ
  exact isomorphic_distinguished _ hT' _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (asIso ψ)
    (by simp) (by simpa using h₂) (by simp [h₃]))

/-- A coproduct of distinguished triangles is distinguished. -/
private lemma coproductTriangle_distinguished {I : Type w} (T : I → Triangle C)
    (hT : ∀ i, T i ∈ distTriang C)
    [HasCoproduct fun i ↦ (T i).obj₁] [HasCoproduct fun i ↦ (T i).obj₂]
    [HasCoproduct fun i ↦ (T i).obj₃] :
    Triangle.mk (Limits.Sigma.map fun i ↦ (T i).mor₁) (Limits.Sigma.map fun i ↦ (T i).mor₂)
        (Limits.Sigma.desc fun i ↦
          (T i).mor₃ ≫ (Sigma.ι (fun i ↦ (T i).obj₁) i)⟦(1 : ℤ)⟧') ∈ distTriang C := by
  obtain ⟨Z, g, h, hT'⟩ := distinguished_cocone_triangle (Limits.Sigma.map fun i ↦ (T i).mor₁)
  choose φ hφ₂ hφ₃ using fun i ↦ complete_distinguished_triangle_morphism (T i) _ (hT i) hT'
    (Sigma.ι (fun i ↦ (T i).obj₁) i) (Sigma.ι (fun i ↦ (T i).obj₂) i) (by simp)
  dsimp at φ hφ₂ hφ₃
  refine distinguished_of_yoneda_exact _ hT' (Limits.Sigma.desc φ) (Sigma.hom_ext _ _ fun i ↦ ?_)
    (Sigma.hom_ext _ _ fun i ↦ ?_) (Sigma.hom_ext _ _ fun i ↦ ?_) (fun u hu ↦ ?_) fun v hv ↦ ?_
  · simp [hφ₂]
  · simp [hφ₃]
  · simp [comp_distTriang_mor_zero₁₂_assoc _ (hT i)]
  · dsimp at u hu
    choose b hb using fun i ↦ Triangle.yoneda_exact₃ (T i) (hT i)
      (Sigma.ι (fun i ↦ (T i).obj₃) i ≫ u)
      (by simpa using Sigma.ι (fun i ↦ (T i).obj₂) i ≫= hu)
    obtain ⟨d, hd⟩ := exists_shift_desc (fun i ↦ (T i).obj₁) (1 : ℤ) b
    exact ⟨d, Sigma.hom_ext _ _ fun i ↦ by simp [hb i, hd i]⟩
  · dsimp at v hv
    choose b hb using fun i ↦ yoneda_exact₁' (T i) (hT i)
      ((Sigma.ι (fun i ↦ (T i).obj₁) i)⟦(1 : ℤ)⟧' ≫ v)
      (by simpa using Sigma.ι (fun i ↦ (T i).obj₃) i ≫= hv)
    obtain ⟨d, hd⟩ := exists_shift_desc (fun i ↦ (T i).obj₂) (1 : ℤ) b
    refine ⟨d, shift_sigma_hom_ext (fun i ↦ (T i).obj₁) (1 : ℤ) fun i ↦ ?_⟩
    dsimp
    rw [hb i, ← Functor.map_comp_assoc, Sigma.ι_map, Functor.map_comp_assoc, hd i]

/-- The shifts of a pretriangulated category preserve products and coproducts. A product of
distinguished triangles is distinguished, and so is a coproduct. -/
@[stacks 0CRG]
theorem shiftFunctor_preservesProductsCoproducts_and_productCoproductTriangle_distinguished
    (I : Type w) :
    (∀ n : ℤ, PreservesLimitsOfShape (Discrete I) (CategoryTheory.shiftFunctor C n)) ∧
    (∀ n : ℤ, PreservesColimitsOfShape (Discrete I) (CategoryTheory.shiftFunctor C n)) ∧
    (∀ T : I → Triangle C, (∀ i, T i ∈ distTriang C) →
      ∀ [HasProduct fun i ↦ (T i).obj₁] [HasProduct fun i ↦ (T i).obj₂]
        [HasProduct fun i ↦ (T i).obj₃] [HasProduct fun i ↦ (T i).obj₁⟦(1 : ℤ)⟧],
        productTriangle T ∈ distTriang C) ∧
    (∀ T : I → Triangle C, (∀ i, T i ∈ distTriang C) →
      ∀ [HasCoproduct fun i ↦ (T i).obj₁] [HasCoproduct fun i ↦ (T i).obj₂]
        [HasCoproduct fun i ↦ (T i).obj₃],
        Triangle.mk (Limits.Sigma.map fun i ↦ (T i).mor₁)
            (Limits.Sigma.map fun i ↦ (T i).mor₂)
            (Limits.Sigma.desc fun i ↦
              (T i).mor₃ ≫ (Limits.Sigma.ι (fun i ↦ (T i).obj₁) i)⟦(1 : ℤ)⟧') ∈
          distTriang C) :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun T hT ↦ productTriangle_distinguished T hT,
    fun T hT ↦ coproductTriangle_distinguished T hT⟩

end Products

end CategoryTheory.Pretriangulated

namespace CategoryTheory.Functor

/-! ### A homological functor composed with a `δ`-functor -/

namespace DeltaFunctorStructure

section Biproducts

variable {𝒜 : Type*} [Category 𝒜] [Preadditive 𝒜] [HasBinaryBiproducts 𝒜]
  {ℬ : Type*} [Category ℬ] [Preadditive ℬ] [HasBinaryBiproducts ℬ] [Balanced ℬ]

/-- If `F(X₁) ⟶ F(X₁ ⊞ X₂) ⟶ F(X₂)` is exact, then `F` preserves the biproduct `X₁ ⊞ X₂`. -/
private lemma preservesBinaryBiproduct_of_exact_map_biprod (F : 𝒜 ⥤ ℬ)
    [F.PreservesZeroMorphisms] {X₁ X₂ : 𝒜}
    (ex : (ShortComplex.mk (F.map (biprod.inl : X₁ ⟶ X₁ ⊞ X₂))
      (F.map (biprod.snd : X₁ ⊞ X₂ ⟶ X₂))
      (by rw [← F.map_comp, biprod.inl_snd, F.map_zero])).Exact) :
    PreservesBinaryBiproduct X₁ X₂ F := by
  have : Mono (F.biprodComparison X₁ X₂) := by
    rw [Preadditive.mono_iff_cancel_zero]
    intro Z f hf
    obtain ⟨g, rfl⟩ := ex.lift' f (by simpa using hf =≫ biprod.snd)
    rw [show g = 0 from by simpa [← F.map_comp] using hf =≫ biprod.fst, zero_comp]
  exact preservesBinaryBiproduct_of_mono_biprodComparison _

end Biproducts

section

open ZeroObject

variable {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] {ℬ : Type*} [Category ℬ] [Abelian ℬ]
  {𝒟 : Type*} [Category 𝒟] [HasZeroObject 𝒟] [HasShift 𝒟 ℤ] [Preadditive 𝒟]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟] {G : 𝒜 ⥤ 𝒟}

/-- A `δ`-functor sends the zero object to a zero object. -/
private lemma isZero_obj_zero (h : DeltaFunctorStructure 𝒜 𝒟 G) :
    IsZero (G.obj (0 : 𝒜)) := by
  have hS : (ShortComplex.mk (𝟙 (0 : 𝒜)) (0 : (0 : 𝒜) ⟶ (0 : 𝒜)) (by simp)).ShortExact :=
    (ShortComplex.Splitting.ofIsIsoOfIsZero _ (by dsimp; infer_instance)
      (isZero_zero 𝒜)).shortExact
  refine Triangle.isZero₃_of_isIso₁ _ (h.distinguished hS) ?_
  dsimp
  rw [G.map_id]
  infer_instance

/-- Let `G` be a `δ`-functor and `H` a homological functor. For a short exact sequence
`0 ⟶ X ⟶ Y ⟶ Z ⟶ 0`, the sequence `Hⁿ(G(X)) ⟶ Hⁿ(G(Y)) ⟶ Hⁿ(G(Z))` is exact. -/
private lemma exact_comp_shift (h : DeltaFunctorStructure 𝒜 𝒟 G) (H : 𝒟 ⥤ ℬ)
    [H.IsHomological] [H.ShiftSequence ℤ] {S : ShortComplex 𝒜} (hS : S.ShortExact) (n : ℤ) :
    (ShortComplex.mk ((G ⋙ H.shift n).map S.f) ((G ⋙ H.shift n).map S.g)
      (H.homologySequence_comp _ (h.distinguished hS) n)).Exact :=
  H.homologySequence_exact₂ _ (h.distinguished hS) n

/-- The functors `Hⁿ ∘ G` are additive. -/
private lemma additive_comp_shift (h : DeltaFunctorStructure 𝒜 𝒟 G) (H : 𝒟 ⥤ ℬ)
    [H.IsHomological] [H.ShiftSequence ℤ] (n : ℤ) : (G ⋙ H.shift n).Additive := by
  have : G.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_map_zero_object (isZero_obj_zero h).isoZero
  have : PreservesBinaryBiproducts (G ⋙ H.shift n) :=
    ⟨fun {X₁ X₂} ↦ preservesBinaryBiproduct_of_exact_map_biprod _
      (exact_comp_shift h H (ShortComplex.Splitting.ofHasBinaryBiproduct X₁ X₂).shortExact n)⟩
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- The morphism of distinguished triangles that a `δ`-functor gives for a morphism of short exact
sequences. -/
private def mapTriangleHom (h : DeltaFunctorStructure 𝒜 𝒟 G) {S S' : ShortComplex 𝒜}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') :
    Triangle.mk (G.map S.f) (G.map S.g) (h.δ hS) ⟶
      Triangle.mk (G.map S'.f) (G.map S'.g) (h.δ hS') :=
  Triangle.homMk _ _ (G.map φ.τ₁) (G.map φ.τ₂) (G.map φ.τ₃)
    (by simpa using (congrArg G.map φ.comm₁₂).symm)
    (by simpa using (congrArg G.map φ.comm₂₃).symm)
    (h.δ_naturality hS hS' φ)

/-- Let `G : 𝒜 ⥤ 𝒟` be a `δ`-functor from an abelian to a pretriangulated category, and let
`H : 𝒟 ⥤ ℬ` be a homological functor to an abelian category with `H⁻¹(G(A)) = 0` for all `A`. Then
the functors `Hⁿ ∘ G` for `n ≥ 0` and the connecting morphisms of the long exact sequences form a
cohomological `δ`-functor: the functors are additive, the long sequences that begin with
`0 ⟶ H⁰(G(A))` are exact, and the connecting morphisms are natural. -/
@[stacks 05SR]
theorem isCohomologicalDeltaFunctor_comp_shift (h : DeltaFunctorStructure 𝒜 𝒟 G)
    (H : 𝒟 ⥤ ℬ) [H.IsHomological] [H.ShiftSequence ℤ]
    (hH : ∀ A : 𝒜, IsZero ((H.shift (-1 : ℤ)).obj (G.obj A)))
    (δ : ∀ {S : ShortComplex 𝒜}, S.ShortExact → ∀ n : ℕ,
      (G ⋙ H.shift (n : ℤ)).obj S.X₃ ⟶ (G ⋙ H.shift ((n : ℤ) + 1)).obj S.X₁)
    (hδ : ∀ {S : ShortComplex 𝒜} (hS : S.ShortExact) (n : ℕ), δ hS n =
      H.homologySequenceδ (Triangle.mk (G.map S.f) (G.map S.g) (h.δ hS)) n ((n : ℤ) + 1) rfl) :
    (∀ n : ℕ, (G ⋙ H.shift (n : ℤ)).Additive) ∧
    (∀ {S : ShortComplex 𝒜}, S.ShortExact → Mono ((G ⋙ H.shift (0 : ℤ)).map S.f)) ∧
    (∀ {S : ShortComplex 𝒜} (_ : S.ShortExact) (n : ℕ),
      ∃ hz : (G ⋙ H.shift (n : ℤ)).map S.f ≫ (G ⋙ H.shift (n : ℤ)).map S.g = 0,
        (ShortComplex.mk _ _ hz).Exact) ∧
    (∀ {S : ShortComplex 𝒜} (hS : S.ShortExact) (n : ℕ),
      ∃ hz : (G ⋙ H.shift (n : ℤ)).map S.g ≫ δ hS n = 0,
        (ShortComplex.mk _ _ hz).Exact) ∧
    (∀ {S : ShortComplex 𝒜} (hS : S.ShortExact) (n : ℕ),
      ∃ hz : δ hS n ≫ (G ⋙ H.shift ((n : ℤ) + 1)).map S.f = 0,
        (ShortComplex.mk _ _ hz).Exact) ∧
    (∀ {S S' : ShortComplex 𝒜} (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') (n : ℕ),
      (G ⋙ H.shift (n : ℤ)).map φ.τ₃ ≫ δ hS' n =
        δ hS n ≫ (G ⋙ H.shift ((n : ℤ) + 1)).map φ.τ₁) := by
  simp only [hδ]
  refine ⟨fun n ↦ additive_comp_shift h H n, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hS ↦ (H.homologySequence_mono_shift_map_mor₁_iff _ (h.distinguished hS) (-1) 0
      (by lia)).2 ((hH _).eq_of_src _ _)
  · exact fun hS n ↦ ⟨_, exact_comp_shift h H hS n⟩
  · exact fun hS n ↦ ⟨H.comp_homologySequenceδ _ (h.distinguished hS) n _ rfl,
      H.homologySequence_exact₃ _ (h.distinguished hS) n _ rfl⟩
  · exact fun hS n ↦ ⟨H.homologySequenceδ_comp _ (h.distinguished hS) n _ rfl,
      H.homologySequence_exact₁ _ (h.distinguished hS) n _ rfl⟩
  · exact fun hS hS' φ n ↦ H.homologySequenceδ_naturality (mapTriangleHom h hS hS' φ) n _ rfl

end

end DeltaFunctorStructure

end CategoryTheory.Functor

section

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- If `(0, b, 0)` and `(0, b', 0)` are endomorphisms of a distinguished triangle, then
`b ∘ b' = 0`. -/
@[stacks 05QP]
theorem comp_middle_zero_of_endomorphisms (T : Triangle C)
    (hT : T ∈ distinguishedTriangles)
    (φ ψ : TriangleMorphism T T)
    (hφ₁ : φ.hom₁ = 0)
    (hψ₃ : ψ.hom₃ = 0) :
    ψ.hom₂ ≫ φ.hom₂ = 0 :=
  comp_eq_zero_of_mor₁_comp_eq_zero_of_comp_mor₂_eq_zero T hT (by simp [hφ₁])
    (by simpa [hψ₃] using ψ.comm₂.symm)

end

/-- A retract of a distinguished triangle is distinguished. -/
theorem retract_distinguished
    {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [CategoryTheory.Pretriangulated C]
    {S D : Triangle C} (hD : D ∈ distTriang C) (ρ : Retract S D) :
    S ∈ distTriang C := by
  have e₁ : ρ.i.hom₁ ≫ ρ.r.hom₁ = 𝟙 S.obj₁ := by rw [← comp_hom₁, ρ.retract, id_hom₁]
  have e₂ : ρ.i.hom₂ ≫ ρ.r.hom₂ = 𝟙 S.obj₂ := by rw [← comp_hom₂, ρ.retract, id_hom₂]
  have e₃ : ρ.i.hom₃ ≫ ρ.r.hom₃ = 𝟙 S.obj₃ := by rw [← comp_hom₃, ρ.retract, id_hom₃]
  have e₁' : ρ.i.hom₁⟦(1 : ℤ)⟧' ≫ ρ.r.hom₁⟦(1 : ℤ)⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, e₁, CategoryTheory.Functor.map_id]
  obtain ⟨Z, g, h, hE⟩ := distinguished_cocone_triangle S.mor₁
  obtain ⟨φ, hφ₂, hφ₃⟩ := complete_distinguished_triangle_morphism D _ hD hE ρ.r.hom₁ ρ.r.hom₂
    ρ.r.comm₁
  dsimp at hφ₂ hφ₃
  refine distinguished_of_yoneda_exact S hE (ρ.i.hom₃ ≫ φ) ?_ ?_ ?_ (fun u hu ↦ ?_) fun v hv ↦ ?_
  · rw [ρ.i.comm₂_assoc, hφ₂, reassoc_of% e₂]
  · rw [Category.assoc, ← hφ₃, ← ρ.i.comm₃_assoc, e₁', Category.comp_id]
  · rw [← Category.comp_id (S.mor₁ ≫ S.mor₂), ← e₃, Category.assoc, ρ.i.comm₂_assoc,
      ρ.i.comm₁_assoc, comp_distTriang_mor_zero₁₂_assoc _ hD, zero_comp, comp_zero]
  · obtain ⟨v, hv⟩ := Triangle.yoneda_exact₃ D hD (ρ.r.hom₃ ≫ u) (by
      rw [ρ.r.comm₂_assoc, hu, comp_zero])
    exact ⟨ρ.i.hom₁⟦(1 : ℤ)⟧' ≫ v, by rw [ρ.i.comm₃_assoc, ← hv, reassoc_of% e₃]⟩
  · obtain ⟨w, hw⟩ := yoneda_exact₁' D hD (ρ.r.hom₁⟦(1 : ℤ)⟧' ≫ v) (by
      rw [ρ.r.comm₃_assoc, hv, comp_zero])
    refine ⟨ρ.i.hom₂⟦(1 : ℤ)⟧' ≫ w, ?_⟩
    rw [← Functor.map_comp_assoc, ρ.i.comm₁, Functor.map_comp_assoc, ← hw, reassoc_of% e₁']

variable {C : Type*} [Category C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` be a distinguished triangle with `Z ⟶ X⟦1⟧` zero. Then `Y ⟶ Z` has a
right inverse, and it gives an isomorphism `X ⊞ Z ≅ Y`. -/
theorem splits_of_mor₃_eq_zero (T : Triangle C) (hT : T ∈ distinguishedTriangles)
    (h0 : T.mor₃ = 0) :
    ∃ s : T.obj₃ ⟶ T.obj₂, s ≫ T.mor₂ = 𝟙 T.obj₃ ∧
      IsIso (biprod.desc T.mor₁ s : T.obj₁ ⊞ T.obj₃ ⟶ T.obj₂) := by
  obtain ⟨s, hs⟩ := Triangle.coyoneda_exact₃ T hT (𝟙 T.obj₃) (by rw [h0, comp_zero])
  exact ⟨s, hs.symm, isIso_biprod_desc_of_distTriang T hT s hs.symm⟩

end
