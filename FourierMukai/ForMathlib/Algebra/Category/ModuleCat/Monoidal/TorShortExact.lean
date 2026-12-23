/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.Monoidal.TensorShortComplex
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Monoidal.Tor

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
-/

open CategoryTheory MonoidalCategory Limits

universe u

noncomputable section

namespace ModuleCat

variable {A : Type u} [CommRing A] {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
  (N : ModuleCat.{u} A)

instance instPreservesFiniteColimitsTensorLeft (X : ModuleCat.{u} A) :
    PreservesFiniteColimits (tensorLeft X) :=
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    (ihom.adjunction X).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

instance instPreservesFiniteColimitsTensorRight (X : ModuleCat.{u} A) :
    PreservesFiniteColimits (tensorRight X) :=
  preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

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
  have : Mono ((tensorShortComplex_shortExact hS P.complex).δ 1 0 rfl) :=
    ((tensorShortComplex_shortExact hS P.complex).homology_exact₃ 1 0 rfl).mono_g
      ((isZero_homology_tensorLeft_succ P S.X₂ 0).eq_of_src _ _)
  have h : Mono (P.homologyZeroToObj (tensorLeft S.X₁)) := inferInstance
  exact mono_comp' (IsIso.mono_of_iso (P.isoLeftDerivedObj (tensorLeft S.X₃) 1).hom)
    (mono_comp' this h)

/-- The diagram chase in the proof of `torOneToTensor_comp_whiskerRight`. -/
private lemma torOneToTensor_diagram {𝒟 : Type*} [Category* 𝒟] [HasZeroMorphisms 𝒟]
    {A B C D E F : 𝒟} (e : A ⟶ B) (δ : B ⟶ C) (z : C ⟶ D) (f : D ⟶ F) (m : C ⟶ E) (z' : E ⟶ F)
    (w₁ : m ≫ z' = z ≫ f) (w₂ : δ ≫ m = 0) : (e ≫ δ ≫ z) ≫ f = 0 := by
  rw [Category.assoc, Category.assoc, ← w₁, reassoc_of% w₂, zero_comp, comp_zero]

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

end ModuleCat
