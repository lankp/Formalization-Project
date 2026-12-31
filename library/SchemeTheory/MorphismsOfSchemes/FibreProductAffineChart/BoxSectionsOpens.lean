/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreProductAffineChart/BoxSectionsOpens.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.GlobalSectionsOverField.Opens
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.GlobalBoxChartCover

/-!
# The map `Γ(U, 𝒫) ⊗ Γ(V, 𝒬) ⟶ Γ(W, 𝒫 ⊠ 𝒬)`

Let `X` and `Y` be schemes over a field `k`.

## Main definitions

* `AlgebraicGeometry.boxSectionMapOpens`: for opens `U`, `V` and `W ≤ pr₁⁻¹U ⊓ pr₂⁻¹V`, the linear
  map that takes `s ⊗ t` to `s ⊠ t`.

## Main results

* `AlgebraicGeometry.sectionsOverFieldRestrict_boxSectionMapOpens`: it commutes with restriction.

## References

* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open AlgebraicGeometry CommRingCat RingHomClass
open DCAG.ExternalTensorPullback

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))
  (P : X.Modules) (Q : Y.Modules)

/-- A morphism over `Spec k` commutes with the maps from `k` to the functions. -/
private theorem appLE_comp_sectionsScalars {Z : Scheme.{u}} (g : Z ⟶ X) (U : X.Opens)
    (W : Z.Opens) (hW : W ≤ g ⁻¹ᵁ U) {f : Z ⟶ Spec (.of k)} (hf : g ≫ a = f) :
    sectionsScalars k a U ≫ g.appLE U W hW = sectionsScalars k f W := by
  subst hf
  exact (Category.assoc _ _ _).trans
    (congrArg (fun φ ↦ (Scheme.ΓSpecIso (.of k)).inv ≫ φ)
      (Scheme.Hom.appLE_comp_appLE g a ⊤ U W _ hW))

/-- The first projection commutes with the maps from `k` to the functions. -/
theorem appLE_fst_comp_sectionsScalars (U : X.Opens) (W : (pullback a b).Opens)
    (hW₁ : W ≤ pullback.fst a b ⁻¹ᵁ U) {f : pullback a b ⟶ Spec (.of k)}
    (hf : pullback.fst a b ≫ a = f) :
    sectionsScalars k a U ≫ (pullback.fst a b).appLE U W hW₁ = sectionsScalars k f W :=
  appLE_comp_sectionsScalars k a _ U W hW₁ hf

/-- The second projection commutes with the maps from `k` to the functions. -/
theorem appLE_snd_comp_sectionsScalars (V : Y.Opens) (W : (pullback a b).Opens)
    (hW₂ : W ≤ pullback.snd a b ⁻¹ᵁ V) {f : pullback a b ⟶ Spec (.of k)}
    (hf : pullback.snd a b ≫ b = f) :
    sectionsScalars k b V ≫ (pullback.snd a b).appLE V W hW₂ = sectionsScalars k f W :=
  appLE_comp_sectionsScalars k b _ V W hW₂ hf

/-- The section `s ⊠ t` over `W` is `k`-linear in `s`. -/
theorem externalTensorSection_smul_left {U : X.Opens} {V : Y.Opens}
    (W : (pullback a b).Opens) (hW₁ : W ≤ pullback.fst a b ⁻¹ᵁ U)
    (hW₂ : W ≤ pullback.snd a b ⁻¹ᵁ V) (c : k) (s : ↑Γ(P, U)) (t : ↑Γ(Q, V)) :
    externalTensorSection a b P Q (sectionsScalars k a U c • s) t W hW₁ hW₂
      = sectionsScalars k (boxBase k a b) W c • externalTensorSection a b P Q s t W hW₁ hW₂ := by
  rw [DCAG.ExternalTensorPullback.externalTensorSection_smul_left]
  refine congrArg (fun r ↦ r • externalTensorSection a b P Q s t W hW₁ hW₂) ?_
  simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom
    (appLE_fst_comp_sectionsScalars k a b U W hW₁ (f := boxBase k a b) rfl) c

/-- The section `s ⊠ t` over `W` is `k`-linear in `t`. -/
theorem externalTensorSection_smul_right {U : X.Opens} {V : Y.Opens}
    (W : (pullback a b).Opens) (hW₁ : W ≤ pullback.fst a b ⁻¹ᵁ U)
    (hW₂ : W ≤ pullback.snd a b ⁻¹ᵁ V) (c : k) (s : ↑Γ(P, U)) (t : ↑Γ(Q, V)) :
    externalTensorSection a b P Q s (sectionsScalars k b V c • t) W hW₁ hW₂
      = sectionsScalars k (boxBase k a b) W c • externalTensorSection a b P Q s t W hW₁ hW₂ := by
  rw [DCAG.ExternalTensorPullback.externalTensorSection_smul_right]
  refine congrArg (fun r ↦ r • externalTensorSection a b P Q s t W hW₁ hW₂) ?_
  simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom
    (appLE_snd_comp_sectionsScalars k a b V W hW₂ (f := boxBase k a b)
      pullback.condition.symm) c

/-- The bilinear map `(s, t) ↦ s ⊠ t` from sections over `U` and `V` to sections over `W`. -/
def boxSectionBilinOpens (U : X.Opens) (V : Y.Opens) (W : (pullback a b).Opens)
    (hW₁ : W ≤ pullback.fst a b ⁻¹ᵁ U) (hW₂ : W ≤ pullback.snd a b ⁻¹ᵁ V) :
    ↑(sectionsOverField k a P U) →ₗ[k] ↑(sectionsOverField k b Q V) →ₗ[k]
      ↑(sectionsOverField k (boxBase k a b) (externalTensorProduct a b P Q) W) :=
  LinearMap.mk₂ k
    (fun s t ↦ externalTensorSection a b P Q s t W hW₁ hW₂)
    (fun s s' t ↦ DCAG.ExternalTensorPullback.externalTensorSection_add_left
      a b P Q s s' t W hW₁ hW₂)
    (fun c s t ↦ externalTensorSection_smul_left k a b P Q W hW₁ hW₂ c s t)
    (fun s t t' ↦ DCAG.ExternalTensorPullback.externalTensorSection_add_right
      a b P Q s t t' W hW₁ hW₂)
    (fun c s t ↦ externalTensorSection_smul_right k a b P Q W hW₁ hW₂ c s t)

/-- The map `Γ(U, 𝒫) ⊗ Γ(V, 𝒬) ⟶ Γ(W, 𝒫 ⊠ 𝒬)` over `k` that takes `s ⊗ t` to `s ⊠ t`. -/
def boxSectionMapOpens (U : X.Opens) (V : Y.Opens) (W : (pullback a b).Opens)
    (hW₁ : W ≤ pullback.fst a b ⁻¹ᵁ U) (hW₂ : W ≤ pullback.snd a b ⁻¹ᵁ V) :
    TensorProduct k ↑(sectionsOverField k a P U) ↑(sectionsOverField k b Q V) →ₗ[k]
      ↑(sectionsOverField k (boxBase k a b) (externalTensorProduct a b P Q) W) :=
  TensorProduct.lift (boxSectionBilinOpens k a b P Q U V W hW₁ hW₂)

/-- The map `boxSectionMapOpens` takes `s ⊗ t` to `s ⊠ t`. -/
@[simp] theorem boxSectionMapOpens_tmul (U : X.Opens) (V : Y.Opens) (W : (pullback a b).Opens)
    (hW₁ : W ≤ pullback.fst a b ⁻¹ᵁ U) (hW₂ : W ≤ pullback.snd a b ⁻¹ᵁ V)
    (s : ↑(sectionsOverField k a P U)) (t : ↑(sectionsOverField k b Q V)) :
    boxSectionMapOpens k a b P Q U V W hW₁ hW₂ (s ⊗ₜ[k] t)
      = externalTensorSection a b P Q s t W hW₁ hW₂ := rfl

/-- The map `boxSectionMapOpens` commutes with restriction in all three opens. -/
theorem sectionsOverFieldRestrict_boxSectionMapOpens
    {U U' : X.Opens} (hU : U' ≤ U) {V V' : Y.Opens} (hV : V' ≤ V)
    {W W' : (pullback a b).Opens} (hW : W' ≤ W)
    (hW₁ : W ≤ pullback.fst a b ⁻¹ᵁ U) (hW₂ : W ≤ pullback.snd a b ⁻¹ᵁ V)
    (hW'₁ : W' ≤ pullback.fst a b ⁻¹ᵁ U') (hW'₂ : W' ≤ pullback.snd a b ⁻¹ᵁ V')
    (z : TensorProduct k ↑(sectionsOverField k a P U) ↑(sectionsOverField k b Q V)) :
    sectionsOverFieldRestrict k (boxBase k a b) (externalTensorProduct a b P Q) hW
        (boxSectionMapOpens k a b P Q U V W hW₁ hW₂ z)
      = boxSectionMapOpens k a b P Q U' V' W' hW'₁ hW'₂
          (TensorProduct.map (sectionsOverFieldRestrict k a P hU)
            (sectionsOverFieldRestrict k b Q hV) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s t =>
    exact (DCAG.ExternalTensorPullback.externalTensorSection_presheaf_map a b P Q s t
      hW₁ hW₂ (hW.trans hW₁) (hW.trans hW₂) (homOfLE hW)).trans <|
      (DCAG.ExternalTensorPullback.externalTensorSection_restrict_left a b P Q hU s t W'
        (hW.trans hW₁) hW'₁ (hW.trans hW₂)).symm.trans
      (DCAG.ExternalTensorPullback.externalTensorSection_restrict_right a b P Q hV
        (P.presheaf.map (homOfLE hU).op s) t W' hW'₁ (hW.trans hW₂) hW'₂).symm
  | add z z' hz hz' => simp only [map_add, hz, hz']

end AlgebraicGeometry
