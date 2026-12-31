/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DiagonalChartPresentation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.LeibnizDerivation.Chart
public import SchemeTheory.MorphismsOfSchemes.DiagonalConormal.Retraction
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Functions near the diagonal over an affine open

Let `f : X ⟶ S` be a morphism of schemes and `U` an affine open of `X` over an affine open `V` of
`S`, and put `R = Γ(S, V)` and `A = Γ(X, U)`. The functions on `p₁⁻¹U ⊓ p₂⁻¹U` are `A ⊗[R] A`, and
the ideal of the diagonal is the kernel of the multiplication `A ⊗[R] A ⟶ A`.

## Main definitions

* `DCAG.DiagonalChart.diagAppLE`: the map on functions of the diagonal.
* `DCAG.DiagonalChart.tensorIsoChart`: the isomorphism `A ⊗[R] A ≅ Γ(X ×_S X, p₁⁻¹U ⊓ p₂⁻¹U)`.

## Main results

* `DCAG.DiagonalChart.includeLeft_tensorIsoChart`, `DCAG.DiagonalChart.includeRight_tensorIsoChart`,
  `DCAG.DiagonalChart.tensorIsoChart_comp_diagAppLE`: the projections and the diagonal under this
  isomorphism.
* `DCAG.DiagonalChart.kaehlerIdeal_eq_comap_ker_diagAppLE`: the ideal of the diagonal.
* `DCAG.DiagonalChart.tensorIsoChart_one_tmul_sub_tmul_one`: the element `1 ⊗ b - b ⊗ 1` is `p₂^♯ b
  - p₁^♯ b`.

## References

* [Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2)
* [Stacks Project, Tag 01UT](https://stacks.math.columbia.edu/tag/01UT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct

universe u

noncomputable section

namespace DCAG.DiagonalChart

section Lmul

variable {R A : CommRingCat.{u}} [Algebra R A]

/-- The composite `A ⟶ A ⊗[R] A ⟶ A` of `a ↦ a ⊗ 1` and the multiplication is the identity. -/
theorem includeLeft_comp_lmulHom :
    CommRingCat.ofHom (S := CommRingCat.of (A ⊗[R] A))
        Algebra.TensorProduct.includeLeftRingHom ≫
      DCAG.DiagonalConormal.lmulHom R A = 𝟙 _ := by
  ext a; simp

/-- The composite `A ⟶ A ⊗[R] A ⟶ A` of `a ↦ 1 ⊗ a` and the multiplication is the identity. -/
theorem includeRight_comp_lmulHom :
    CommRingCat.ofHom (S := CommRingCat.of (A ⊗[R] A))
        Algebra.TensorProduct.includeRight.toRingHom ≫
      DCAG.DiagonalConormal.lmulHom R A = 𝟙 _ := by
  ext a; simp

end Lmul

/-! ### The tensor product as a pushout -/

section Tensor

variable {R A : CommRingCat.{u}} (φ : R ⟶ A) [Algebra R A]
  (halg : CommRingCat.ofHom (algebraMap R A) = φ)

include halg

/-- The ring `A ⊗[R] A` is the pushout of `R ⟶ A` with itself. -/
theorem isPushout_tensor :
    IsPushout φ φ
      (CommRingCat.ofHom (S := CommRingCat.of (A ⊗[R] A))
        Algebra.TensorProduct.includeLeftRingHom)
      (CommRingCat.ofHom (S := CommRingCat.of (A ⊗[R] A))
        Algebra.TensorProduct.includeRight.toRingHom) :=
  halg ▸ CommRingCat.isPushout_tensorProduct R A A

/-- The isomorphism of `A ⊗[R] A` with the pushout of `R ⟶ A` with itself. -/
def tensorIsoPushout : CommRingCat.of (A ⊗[R] A) ≅ pushout φ φ :=
  (isPushout_tensor φ halg).isoPushout

/-- The isomorphism `tensorIsoPushout` takes the left inclusion to `pushout.inl`. -/
theorem includeLeft_tensorIsoPushout :
    CommRingCat.ofHom (S := CommRingCat.of (A ⊗[R] A))
        Algebra.TensorProduct.includeLeftRingHom ≫ (tensorIsoPushout φ halg).hom =
      pushout.inl φ φ :=
  (isPushout_tensor φ halg).inl_isoPushout_hom

/-- The isomorphism `tensorIsoPushout` takes the right inclusion to `pushout.inr`. -/
theorem includeRight_tensorIsoPushout :
    CommRingCat.ofHom (S := CommRingCat.of (A ⊗[R] A))
        Algebra.TensorProduct.includeRight.toRingHom ≫ (tensorIsoPushout φ halg).hom =
      pushout.inr φ φ :=
  (isPushout_tensor φ halg).inr_isoPushout_hom

/-- Two ring maps from `A ⊗[R] A` are equal if they agree on both copies of `A`. -/
theorem tensor_hom_ext {T : CommRingCat.{u}} {k k' : CommRingCat.of (A ⊗[R] A) ⟶ T}
    (hl : CommRingCat.ofHom (S := CommRingCat.of (A ⊗[R] A))
        Algebra.TensorProduct.includeLeftRingHom ≫ k =
      CommRingCat.ofHom (S := CommRingCat.of (A ⊗[R] A))
        Algebra.TensorProduct.includeLeftRingHom ≫ k')
    (hr : CommRingCat.ofHom (S := CommRingCat.of (A ⊗[R] A))
        Algebra.TensorProduct.includeRight.toRingHom ≫ k =
      CommRingCat.ofHom (S := CommRingCat.of (A ⊗[R] A))
        Algebra.TensorProduct.includeRight.toRingHom ≫ k') :
    k = k' :=
  (isPushout_tensor φ halg).hom_ext hl hr

end Tensor

/-! ### Functions on `p₁⁻¹U ⊓ p₂⁻¹U` -/

section Chart

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V)

/-- The map from the pushout of `Γ(S, V) ⟶ Γ(X, U)` with itself to the functions on `p₁⁻¹U ⊓ p₂⁻¹U`.
-/
abbrev chartPushoutSection :
    pushout (f.appLE V U hUV) (f.appLE V U hUV) ⟶
      Γ(Limits.pullback f f, DCAG.LeibnizDerivation.ambientChart f U) :=
  AlgebraicGeometry.pushoutSection (IsPullback.of_hasPullback f f) hUV hUV rfl

/-- For affine `U` and `V` the map `chartPushoutSection` is an isomorphism. -/
theorem isIso_chartPushoutSection (hV : IsAffineOpen V) (hU : IsAffineOpen U) :
    IsIso (chartPushoutSection f V U hUV) :=
  AlgebraicGeometry.isIso_pushoutSection_of_isAffineOpen _ hUV hUV rfl hV hU hU

/-- The map `chartPushoutSection` is `p₁^♯` on the first summand. -/
theorem inl_chartPushoutSection :
    pushout.inl (f.appLE V U hUV) (f.appLE V U hUV) ≫ chartPushoutSection f V U hUV =
      (pullback.fst f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
        (DCAG.LeibnizDerivation.ambientChart_le_fst_preimage f U) :=
  pushout.inl_desc _ _ _

/-- The map `chartPushoutSection` is `p₂^♯` on the second summand. -/
theorem inr_chartPushoutSection :
    pushout.inr (f.appLE V U hUV) (f.appLE V U hUV) ≫ chartPushoutSection f V U hUV =
      (pullback.snd f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
        (DCAG.LeibnizDerivation.ambientChart_le_snd_preimage f U) :=
  pushout.inr_desc _ _ _

/-- The map on functions of the diagonal, from `ambientChart f U` to `U`. -/
abbrev diagAppLE :
    Γ(Limits.pullback f f, DCAG.LeibnizDerivation.ambientChart f U) ⟶ Γ(X, U) :=
  (pullback.diagonal f).appLE (DCAG.LeibnizDerivation.ambientChart f U) U
    (DCAG.LeibnizDerivation.le_diagonal_preimage_ambientChart f U)

/-- For a retraction `g` of the diagonal, `Δ^♯ ∘ g^♯` is the identity of `Γ(X, U)`. -/
private theorem appLE_comp_diagAppLE_of_diagonal_comp_eq_id (g : Limits.pullback f f ⟶ X)
    (hg : pullback.diagonal f ≫ g = 𝟙 X)
    (hle : DCAG.LeibnizDerivation.ambientChart f U ≤ g ⁻¹ᵁ U) :
    g.appLE U (DCAG.LeibnizDerivation.ambientChart f U) hle ≫ diagAppLE f U = 𝟙 Γ(X, U) := by
  rw [Scheme.Hom.appLE_comp_appLE]
  refine ((DCAG.DiagonalConormal.appLE_congr hg U U _ (by simp)).trans
      (DCAG.DiagonalConormal.id_appLE U U _ (le_refl U))).trans ?_
  exact X.presheaf.map_id _

/-- The composite `Δ^♯ ∘ p₁^♯` is the identity of `Γ(X, U)`. -/
theorem fst_appLE_comp_diagAppLE :
    (pullback.fst f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
        (DCAG.LeibnizDerivation.ambientChart_le_fst_preimage f U) ≫ diagAppLE f U =
      𝟙 Γ(X, U) :=
  appLE_comp_diagAppLE_of_diagonal_comp_eq_id f U _ (pullback.diagonal_fst f) _

/-- The composite `Δ^♯ ∘ p₂^♯` is the identity of `Γ(X, U)`. -/
theorem snd_appLE_comp_diagAppLE :
    (pullback.snd f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
        (DCAG.LeibnizDerivation.ambientChart_le_snd_preimage f U) ≫ diagAppLE f U =
      𝟙 Γ(X, U) :=
  appLE_comp_diagAppLE_of_diagonal_comp_eq_id f U _ (pullback.diagonal_snd f) _

end Chart

section Presentation

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V)
  [Algebra Γ(S, V) Γ(X, U)]
  (halg : CommRingCat.ofHom (algebraMap Γ(S, V) Γ(X, U)) = f.appLE V U hUV)
  (hV : IsAffineOpen V) (hU : IsAffineOpen U)

/-- For affine opens `U` over `V`, the isomorphism of `Γ(X, U) ⊗ Γ(X, U)` over `Γ(S, V)` with the
functions on `p₁⁻¹U ⊓ p₂⁻¹U`. -/
def tensorIsoChart :
    CommRingCat.of ((Γ(X, U) : Type u) ⊗[Γ(S, V)] Γ(X, U)) ≅
      Γ(Limits.pullback f f, DCAG.LeibnizDerivation.ambientChart f U) :=
  tensorIsoPushout (f.appLE V U hUV) halg ≪≫
    @asIso _ _ _ _ (chartPushoutSection f V U hUV)
      (isIso_chartPushoutSection f V U hUV hV hU)

/-- Under `tensorIsoChart` the map `a ↦ a ⊗ 1` is `p₁^♯`. -/
theorem includeLeft_tensorIsoChart :
    CommRingCat.ofHom (S := CommRingCat.of ((Γ(X, U) : Type u) ⊗[Γ(S, V)] Γ(X, U)))
        Algebra.TensorProduct.includeLeftRingHom ≫
      (tensorIsoChart f V U hUV halg hV hU).hom =
      (pullback.fst f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
        (DCAG.LeibnizDerivation.ambientChart_le_fst_preimage f U) := by
  rw [tensorIsoChart, Iso.trans_hom, ← Category.assoc,
    includeLeft_tensorIsoPushout (f.appLE V U hUV) halg, asIso_hom,
    inl_chartPushoutSection]

/-- Under `tensorIsoChart` the map `a ↦ 1 ⊗ a` is `p₂^♯`. -/
theorem includeRight_tensorIsoChart :
    CommRingCat.ofHom (S := CommRingCat.of ((Γ(X, U) : Type u) ⊗[Γ(S, V)] Γ(X, U)))
        Algebra.TensorProduct.includeRight.toRingHom ≫
      (tensorIsoChart f V U hUV halg hV hU).hom =
      (pullback.snd f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
        (DCAG.LeibnizDerivation.ambientChart_le_snd_preimage f U) := by
  rw [tensorIsoChart, Iso.trans_hom, ← Category.assoc,
    includeRight_tensorIsoPushout (f.appLE V U hUV) halg, asIso_hom,
    inr_chartPushoutSection]

/-- Under `tensorIsoChart` the map `Δ^♯` is the multiplication. -/
theorem tensorIsoChart_comp_diagAppLE :
    (tensorIsoChart f V U hUV halg hV hU).hom ≫ diagAppLE f U =
      DCAG.DiagonalConormal.lmulHom Γ(S, V) Γ(X, U) := by
  refine tensor_hom_ext (f.appLE V U hUV) halg ?_ ?_
  · rw [← Category.assoc, includeLeft_tensorIsoChart, fst_appLE_comp_diagAppLE]
    exact (includeLeft_comp_lmulHom (R := Γ(S, V)) (A := Γ(X, U))).symm
  · rw [← Category.assoc, includeRight_tensorIsoChart, snd_appLE_comp_diagAppLE]
    exact (includeRight_comp_lmulHom (R := Γ(S, V)) (A := Γ(X, U))).symm

/-- Under `tensorIsoChart` the ideal of the diagonal is the kernel of the multiplication. -/
theorem kaehlerIdeal_eq_comap_ker_diagAppLE :
    KaehlerDifferential.ideal Γ(S, V) Γ(X, U) =
      Ideal.comap (tensorIsoChart f V U hUV halg hV hU).hom.hom
        (RingHom.ker (diagAppLE f U).hom) := by
  rw [RingHom.comap_ker, ← CommRingCat.hom_comp,
    tensorIsoChart_comp_diagAppLE f V U hUV halg hV hU]
  exact (DCAG.DiagonalConormal.ker_lmulHom Γ(S, V) Γ(X, U)).symm

/-- The isomorphism `tensorIsoChart` takes `1 ⊗ b - b ⊗ 1` to `p₂^♯ b - p₁^♯ b`. -/
theorem tensorIsoChart_one_tmul_sub_tmul_one (b : Γ(X, U)) :
    (tensorIsoChart f V U hUV halg hV hU).hom.hom
        ((1 : Γ(X, U)) ⊗ₜ[Γ(S, V)] b - b ⊗ₜ[Γ(S, V)] (1 : Γ(X, U))) =
      ((pullback.snd f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
          (DCAG.LeibnizDerivation.ambientChart_le_snd_preimage f U)).hom b -
        ((pullback.fst f f).appLE U (DCAG.LeibnizDerivation.ambientChart f U)
          (DCAG.LeibnizDerivation.ambientChart_le_fst_preimage f U)).hom b := by
  rw [map_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact congr($(includeRight_tensorIsoChart f V U hUV halg hV hU) b)
  · exact congr($(includeLeft_tensorIsoChart f V U hUV halg hV hU) b)

end Presentation

end DCAG.DiagonalChart
