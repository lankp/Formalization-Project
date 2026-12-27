/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.Monoidal.TensorShortComplex
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# The Tor sequence of a short exact sequence with flat middle term

For a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of modules over a commutative ring `A` with `X₂`
flat, and an `A`-module `N`, the sequence
$$0 \to \operatorname{Tor}^A_1(X_3, N) \to X_1 \otimes_A N \to X_2 \otimes_A N \to X_3 \otimes_A N
\to 0$$ is exact.

## Main definitions

* `ModuleCat.torOneToTensor`: the first map.

## Main results

* `ModuleCat.mono_torOneToTensor`, `ModuleCat.exact_torOneToTensor`,
  `ModuleCat.exact_and_epi_whiskerRight`: the exactness.
* `ModuleCat.torOneToTensor_isoLeftDerivedObj_inv_class`: the first map on the classes of cycles,
  for any projective resolution of `N`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits

universe u

noncomputable section

namespace ModuleCat

variable {A : Type u} [CommRing A] {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
  (N : ModuleCat.{u} A)

/-- The connecting homomorphism $\operatorname{Tor}^A_1(X_3, N) \to X_1 \otimes_A N$ of a short
exact sequence `0 → X₁ → X₂ → X₃ → 0`: that of the sequence tensored with a projective resolution of
`N`. -/
def torOneToTensor : ((Tor (ModuleCat.{u} A) 1).obj S.X₃).obj N ⟶ S.X₁ ⊗ N :=
  let P := projectiveResolution N
  (P.isoLeftDerivedObj (tensorLeft S.X₃) 1).hom ≫
    (tensorShortComplex_shortExact hS P.complex).δ 1 0 rfl ≫ P.homologyZeroToObj (tensorLeft S.X₁)

/-- For `X₂` flat, the map $\operatorname{Tor}^A_1(X_3, N) \to X_1 \otimes_A N$ is injective. -/
instance mono_torOneToTensor [Module.Flat A S.X₂] : Mono (torOneToTensor hS N) := by
  let P := projectiveResolution N
  have := mono_δ_tensorShortComplex hS P
  have h : Mono (P.homologyZeroToObj (tensorLeft S.X₁)) := inferInstance
  exact mono_comp' (IsIso.mono_of_iso (P.isoLeftDerivedObj (tensorLeft S.X₃) 1).hom)
    (mono_comp' this h)

/-- The diagram chase in the proof of `torOneToTensor_comp_whiskerRight`. -/
private lemma torOneToTensor_diagram {𝒟 : Type*} [Category* 𝒟] [HasZeroMorphisms 𝒟]
    {A B C D E F : 𝒟} (e : A ⟶ B) (δ : B ⟶ C) (z : C ⟶ D) (f : D ⟶ F) (m : C ⟶ E) (z' : E ⟶ F)
    (w₁ : m ≫ z' = z ≫ f) (w₂ : δ ≫ m = 0) : (e ≫ δ ≫ z) ≫ f = 0 := by
  rw [Category.assoc, Category.assoc, ← w₁, reassoc_of% w₂, zero_comp, comp_zero]

/-- For a short exact sequence $0\to X_1\to X_2\to X_3\to0$ of `A`-modules, the composite
$\operatorname{Tor}^A_1(X_3,N)\to X_1\otimes_AN\to X_2\otimes_AN$ is zero. -/
lemma torOneToTensor_comp_whiskerRight : torOneToTensor hS N ≫ S.f ▷ N = 0 := by
  let P := projectiveResolution N
  exact torOneToTensor_diagram _ _ _ _ _ _ (P.homologyMap_comp_homologyZeroToObj (tensorLeft S.X₁)
    ((tensoringLeft (ModuleCat.{u} A)).map S.f))
      ((tensorShortComplex_shortExact hS P.complex).δ_comp 1 0 rfl)

/-- The sequence $\operatorname{Tor}^A_1(X_3, N) \to X_1 \otimes_A N \to X_2 \otimes_A N$ is
exact. -/
theorem exact_torOneToTensor :
    (ShortComplex.mk _ _ (torOneToTensor_comp_whiskerRight hS N)).Exact := by
  let P := projectiveResolution N
  let hT := tensorShortComplex_shortExact hS P.complex
  let e₁ := P.isoLeftDerivedObj (tensorLeft S.X₃) 1
  let e₂ := asIso (P.homologyZeroToObj (tensorLeft S.X₁))
  let e₃ := asIso (P.homologyZeroToObj (tensorLeft S.X₂))
  refine ShortComplex.exact_of_iso (ShortComplex.isoMk e₁.symm e₂ e₃ ?_ ?_)
    (hT.homology_exact₁ 1 0 rfl)
  · exact Iso.inv_hom_id_assoc e₁ (hT.δ 1 0 rfl ≫ e₂.hom)
  · exact (P.homologyMap_comp_homologyZeroToObj (tensorLeft S.X₁)
      ((tensoringLeft (ModuleCat.{u} A)).map S.f)).symm

include hS in
/-- For a short exact sequence `0 → X₁ → X₂ → X₃ → 0` the sequence
$X_1 \otimes_A N \to X_2 \otimes_A N \to X_3 \otimes_A N \to 0$ is exact. -/
theorem exact_and_epi_whiskerRight : (S.map (tensorRight N)).Exact ∧ Epi (S.g ▷ N) :=
  (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (tensorRight N)).1
    inferInstance S hS

/-! ### The connecting homomorphism on cycles -/

section Resolution

variable {N} (Q : ProjectiveResolution N)

/-- The isomorphism of `Tor` with the homology of a tensored projective resolution `Q` of `N`,
through a morphism from `Q` to the chosen resolution. -/
lemma isoLeftDerivedObj_inv_eq_comp_lift (X : ModuleCat.{u} A) (n : ℕ) :
    (Q.isoLeftDerivedObj (tensorLeft X) n).inv = HomologicalComplex.homologyMap
        (((tensorLeft X).mapHomologicalComplex _).map
          (ProjectiveResolution.lift (𝟙 N) Q (projectiveResolution N))) n ≫
      ((projectiveResolution N).isoLeftDerivedObj (tensorLeft X) n).inv := by
  have h := ProjectiveResolution.isoLeftDerivedObj_inv_naturality (𝟙 N) Q (projectiveResolution N)
    (ProjectiveResolution.lift (𝟙 N) Q (projectiveResolution N))
      (ProjectiveResolution.lift_commutes_zero _ _ _) (tensorLeft X) n
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

/-- The connecting homomorphism on cycles, for the chosen projective resolution `P` of `N`: if `z`
is a cycle of `X₃ ⊗ P` of degree one, `w` in `X₂ ⊗ P₁` is over `z` and `x` in `X₁ ⊗ P₀` goes to the
differential of `w`, the class of `z` goes to the image of `x` in `X₁ ⊗ N`. -/
private lemma torOneToTensor_projectiveResolution_class
    (z : LinearMap.ker ((((tensorLeft S.X₃).mapHomologicalComplex _).obj
      (projectiveResolution N).complex).d 1 0).hom)
    (w : (S.X₂ ⊗ (projectiveResolution N).complex.X 1 : ModuleCat.{u} A))
    (hw : (S.g ▷ (projectiveResolution N).complex.X 1) w = z.1)
    (x : (S.X₁ ⊗ (projectiveResolution N).complex.X 0 : ModuleCat.{u} A))
    (hx : (S.f ▷ (projectiveResolution N).complex.X 0) x =
      (S.X₂ ◁ (projectiveResolution N).complex.d 1 0) w) :
    torOneToTensor hS N (((projectiveResolution N).isoLeftDerivedObj (tensorLeft S.X₃) 1).inv
      ((((tensorLeft S.X₃).mapHomologicalComplex _).obj
        (projectiveResolution N).complex).moduleCatHomologyClass 2 1 0 (by simp) (by simp) z)) =
          (S.X₁ ◁ (projectiveResolution N).π.f 0) x := by
  let P := projectiveResolution N
  let hT := tensorShortComplex_shortExact hS P.complex
  have hx' : ((tensorShortComplex S P.complex).X₁.d 0 0).hom x = 0 :=
    congrArg (fun ψ : (tensorShortComplex S P.complex).X₁.X 0 ⟶ _ ↦ ψ.hom x)
      (HomologicalComplex.shape _ 0 0 (by simp))
  have h₀ : (P.isoLeftDerivedObj (tensorLeft S.X₃) 1).inv ≫ torOneToTensor hS N =
      hT.δ 1 0 rfl ≫ P.homologyZeroToObj (tensorLeft S.X₁) :=
    Iso.inv_hom_id_assoc _ _
  have h₁ := hT.δ_moduleCatHomologyClass 1 0 rfl 2 0 (by simp) (by simp) z w hw ⟨x, hx'⟩ hx
  exact (ConcreteCategory.congr_hom h₀ _).trans
    ((congrArg (P.homologyZeroToObj (tensorLeft S.X₁)).hom h₁).trans
      (P.homologyZeroToObj_moduleCatHomologyClass (tensorLeft S.X₁) ⟨x, hx'⟩))

/-- **The connecting homomorphism on cycles.**  Let `0 → X₁ → X₂ → X₃ → 0` be a short exact sequence
and `Q` a projective resolution of `N`.  Let `z` be a cycle of `X₃ ⊗ Q` of degree one, let `w` in
`X₂ ⊗ Q₁` be over `z` and let `x` in `X₁ ⊗ Q₀` go to the differential of `w`.  The connecting
homomorphism $\operatorname{Tor}^A_1(X_3, N) \to X_1 \otimes_A N$ sends the class of `z` to the
image of `x` in `X₁ ⊗ N`. -/
theorem torOneToTensor_isoLeftDerivedObj_inv_class
    (z : LinearMap.ker ((((tensorLeft S.X₃).mapHomologicalComplex _).obj Q.complex).d 1 0).hom)
    (w : (S.X₂ ⊗ Q.complex.X 1 : ModuleCat.{u} A)) (hw : (S.g ▷ Q.complex.X 1) w = z.1)
    (x : (S.X₁ ⊗ Q.complex.X 0 : ModuleCat.{u} A))
    (hx : (S.f ▷ Q.complex.X 0) x = (S.X₂ ◁ Q.complex.d 1 0) w) :
    torOneToTensor hS N ((Q.isoLeftDerivedObj (tensorLeft S.X₃) 1).inv
      ((((tensorLeft S.X₃).mapHomologicalComplex _).obj Q.complex).moduleCatHomologyClass 2 1 0
        (by simp) (by simp) z)) = (S.X₁ ◁ Q.π.f 0) x := by
  let P := projectiveResolution N
  let φ := ProjectiveResolution.lift (𝟙 N) Q P
  have hφ (X : ModuleCat.{u} A) (y : (X ⊗ Q.complex.X 1 : ModuleCat.{u} A)) :
      (X ◁ P.complex.d 1 0) ((X ◁ φ.f 1) y) = (X ◁ φ.f 0) ((X ◁ Q.complex.d 1 0) y) := by
    have h := (whiskerLeft_comp X (φ.f 1) (P.complex.d 1 0)).symm.trans
      ((congrArg (X ◁ ·) (φ.comm 1 0)).trans (whiskerLeft_comp X _ _))
    exact ConcreteCategory.congr_hom h y
  have hz : (S.X₃ ◁ P.complex.d 1 0) ((S.X₃ ◁ φ.f 1) z.1) = 0 :=
    (hφ S.X₃ z.1).trans ((congrArg (S.X₃ ◁ φ.f 0).hom z.2).trans (map_zero _))
  have h₁ := (ConcreteCategory.congr_hom (isoLeftDerivedObj_inv_eq_comp_lift Q S.X₃ 1)
    ((((tensorLeft S.X₃).mapHomologicalComplex _).obj Q.complex).moduleCatHomologyClass 2 1 0
      (by simp) (by simp) z)).trans (congrArg (P.isoLeftDerivedObj (tensorLeft S.X₃) 1).inv.hom
        (HomologicalComplex.homologyMap_moduleCatHomologyClass 2 1 0 (by simp) (by simp)
          (((tensorLeft S.X₃).mapHomologicalComplex _).map φ) z hz))
  have h₂ := torOneToTensor_projectiveResolution_class hS ⟨(S.X₃ ◁ φ.f 1) z.1, hz⟩
    ((S.X₂ ◁ φ.f 1) w)
    ((ConcreteCategory.congr_hom (whisker_exchange S.g (φ.f 1)) w).trans
      (congrArg (S.X₃ ◁ φ.f 1).hom hw)) ((S.X₁ ◁ φ.f 0) x)
    ((ConcreteCategory.congr_hom (whisker_exchange S.f (φ.f 0)) x).trans
      ((congrArg (S.X₂ ◁ φ.f 0).hom hx).trans (hφ S.X₂ w).symm))
  have h₃ : S.X₁ ◁ φ.f 0 ≫ S.X₁ ◁ P.π.f 0 = S.X₁ ◁ Q.π.f 0 :=
    (whiskerLeft_comp _ _ _).symm.trans (congrArg (S.X₁ ◁ ·)
      ((ProjectiveResolution.lift_commutes_zero _ _ _).trans (Category.comp_id _)))
  exact (congrArg (torOneToTensor hS N).hom h₁).trans
    (h₂.trans (ConcreteCategory.congr_hom h₃ x))

end Resolution

end ModuleCat
