/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.IntegralTransform.Basic
public import FourierMukai.IntegralTransform.Kernels.Induced.Defs
public import FourierMukai.Mates.Qcqs
public import FourierMukai.RelativelyQuasiPerfect.UpperShriekPullback
public import FourierMukai.WeakApproximability.AlgebraicSpace.Recollement

/-!
# GL26 Definition C.3: 2-morphisms induced by morphisms of kernels

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), Appendix C,
**Definition C.3** (`cmp:def:induced`).  Let `f_i : Y_i ⟶ S` be proper flat morphisms of Noetherian
algebraic spaces and `p_i : Y₁ ×_S Y₂ ⟶ Y_i` the projections.  A morphism
`w : M ⟶ N` in `D_qc(Y₁ ×_S Y₂)` induces `Φ_w : Φ_M ⇒ Φ_N` with components
`(Φ_w)_A = R(p₂)_*(L(p₁)^*A ⊗^L w)`; a 2-morphism `Φ_M ⇒ Φ_N` is **induced by a morphism of
kernels** if it is of the form `Φ_w`.

## Main definitions

* `IsInducedByKernelMorphism α`: `α = Φ_w` for some `w`.

## Main results

The transformations `spanTransformMap p q w : spanTransform p q M ⟶ spanTransform p q N`, for a span
`Y₁ ←p− W −q→ Y₂`, and `transformOverMap g₁ g₂ w`, for `W = Y₁ ×_Z Y₂` (GL26's `Φ_w`), and the
compatibility of `Φ_K` with the shifts are defined in
`FourierMukai/IntegralTransform/Kernels/Induced/Defs.lean`.

* `transformOverMap_app`: the components of `Φ_w` are `Rq_*(Lp^*A ⊗^L w)`; `transformOverMap_id`,
  `transformOverMap_comp`: `Φ_w` is functorial in `w`.
* `isTriangulated_spanTransform`, `isTriangulated_transformOver`: `Φ_K` is triangulated.
* `spanTransformMap_commShift`, `transformOverMap_commShift`: `Φ_w` commutes with the shifts, i.e.
  is a 2-morphism of `Triang` (Definition B.6, `def:trinat_trans`; Mathlib's `NatTrans.CommShift`),
  from the two-variable shift structure `commShift₂` of AxiomMath's derived tensor product.

## Implementation notes

### Formal statements

* `Φ_w` is defined on all of `D(𝒪_{Y₁})` and for any kernels (GL26: `A ∈ D_qc(Y₁)`, `M, N` in
  `D_qc`, `f_i` proper flat between Noetherian spaces); the hypotheses are not needed to define it.
* `Triang` is rendered as triangulated categories with functors and natural transformations that
  commute with the shifts (Mathlib's `Functor.CommShift`, `NatTrans.CommShift`).

## References

* [GL26] Definitions B.6 and C.3.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.IntegralTransform

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Span

variable {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)

/-- For a morphism of kernels `w : M ⟶ N` on a span `Y₁ ⟵ W ⟶ Y₂` with legs `p` and `q`, the
component of `Φ_w` at `A` is `Rq_*(Lp^*A ⊗ᴸ w)`. -/
theorem spanTransformMap_app {M N : D B S hS W} (w : M ⟶ N) (A : D B S hS Y₁) :
    (spanTransformMap p q w).app A = (push q).map (((tensor W).obj ((pull p).obj A)).map w) :=
  rfl

/-- The identity of a kernel on a span induces the identity of its transform. -/
@[simp]
theorem spanTransformMap_id (M : D B S hS W) : spanTransformMap p q (𝟙 M) = 𝟙 _ := by
  ext A
  simp [spanTransformMap_app]; rfl

/-- The transformation of span transforms induced by a morphism of kernels is compatible with
composition: `Φ_{w ≫ w'} = Φ_w ≫ Φ_{w'}`. -/
@[simp]
theorem spanTransformMap_comp {M N P : D B S hS W} (w : M ⟶ N) (w' : N ⟶ P) :
    spanTransformMap p q (w ≫ w') = spanTransformMap p q w ≫ spanTransformMap p q w' := by
  ext A
  simp [spanTransformMap_app]; rfl

end Span

section Over

variable {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z)

/-- For a morphism `w : M ⟶ N` of kernels on `Y₁ ×_Z Y₂` with projections `p₁`, `p₂`, the component
of `Φ_w` at `A` is `R(p₂)_*(L(p₁)^*A ⊗ᴸ w)`. -/
theorem transformOverMap_app {M N : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) (A : D B S hS Y₁) :
    (transformOverMap g₁ g₂ w).app A =
      (push (pullback.snd g₁ g₂)).map
        (((tensor _).obj ((pull (pullback.fst g₁ g₂)).obj A)).map w) :=
  rfl

/-- The identity of a kernel on `Y₁ ×_Z Y₂` induces the identity of its transform. -/
@[simp]
theorem transformOverMap_id (M : D B S hS (pullback g₁ g₂)) :
    transformOverMap g₁ g₂ (𝟙 M) = 𝟙 _ :=
  spanTransformMap_id _ _ M

/-- The transformation induced by a morphism of kernels on `Y₁ ×_Z Y₂` is compatible with
composition: `Φ_{w ≫ w'} = Φ_w ≫ Φ_{w'}`. -/
@[simp]
theorem transformOverMap_comp {M N P : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) (w' : N ⟶ P) :
    transformOverMap g₁ g₂ (w ≫ w') = transformOverMap g₁ g₂ w ≫ transformOverMap g₁ g₂ w' :=
  spanTransformMap_comp _ _ w w'

/-- **Definition C.3** (`cmp:def:induced`): a 2-morphism `Φ_M ⇒ Φ_N` is **induced by a morphism
of kernels** if it is `Φ_w` for some `w : M ⟶ N`. -/
def IsInducedByKernelMorphism {M N : D B S hS (pullback g₁ g₂)}
    (α : transformOver g₁ g₂ M ⟶ transformOver g₁ g₂ N) : Prop :=
  ∃ w : M ⟶ N, α = transformOverMap g₁ g₂ w

end Over

/-- The isomorphism of `Φ_K` with the composite of `Lp^*`, `- ⊗^L K` and `Rq_*` commutes with the
shifts. -/
instance spanTransformIsoComp_hom_commShift {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁)
    (q : W ⟶ Y₂) (K : D B S hS W) : NatTrans.CommShift (spanTransformIsoComp p q K).hom ℤ :=
  have : NatTrans.CommShift (spanTransformIsoComp p q K).symm.hom ℤ :=
    Functor.CommShift.ofIso_compatibility _ ℤ
  inferInstanceAs (NatTrans.CommShift (spanTransformIsoComp p q K).symm.inv ℤ)

/-- `Φ_K = Rq_*(Lp^*(-) ⊗^L K)` is triangulated: the composite of `Lp^*`, `- ⊗^L K` and `Rq_*`. -/
instance isTriangulated_spanTransform {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁) (q : W ⟶ Y₂)
    (K : D B S hS W) : (spanTransform p q K).IsTriangulated :=
  (Functor.isTriangulated_iff_of_iso (spanTransformIsoComp p q K)).2 inferInstance

/-- **Definition C.3** (`cmp:def:induced`), the clause "`Φ_w` is a 2-morphism in `Triang`": for a
span `Y₁ ←p− W −q→ Y₂` and `w : M ⟶ N` in `D(𝒪_W)`, `Φ_w` commutes with the shifts (Mathlib's
`NatTrans.CommShift`, GL26 Definition B.6), `Φ_M`, `Φ_N` carrying `instCommShiftSpanTransform`.
`- ⊗^L w` commutes with the shifts by the two-variable shift structure `commShift₂` of AxiomMath's
derived tensor product (`Functor.CommShift₂.commShift_flip_map`); whiskering by `Lp^*` and `Rq_*`
preserves this. -/
instance spanTransformMap_commShift {Y₁ Y₂ W : AlgebraicSpaces B S hS} (p : W ⟶ Y₁)
    (q : W ⟶ Y₂) {M N : D B S hS W} (w : M ⟶ N) :
    NatTrans.CommShift (spanTransformMap p q w) ℤ := by
  have : NatTrans.CommShift ((tensor W).flip.map w) ℤ :=
    (smallEtaleDerivedTensorProduct B S hS W).commShift₂.commShift_flip_map w
  have h : spanTransformMap p q w = (spanTransformIsoComp p q M).hom ≫
      Functor.whiskerLeft (pull p) (Functor.whiskerRight ((tensor W).flip.map w) (push q)) ≫
        (spanTransformIsoComp p q N).inv := by
    ext A
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [h]
  infer_instance

/-- `Φ_K` over `Z` is triangulated (`isTriangulated_spanTransform`). -/
instance isTriangulated_transformOver {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z)
    (g₂ : Y₂ ⟶ Z) (K : D B S hS (pullback g₁ g₂)) : (transformOver g₁ g₂ K).IsTriangulated :=
  isTriangulated_spanTransform _ _ K

/-- **Definition C.3** (`cmp:def:induced`): `Φ_w : Φ_M ⇒ Φ_N` is a 2-morphism of `Triang`
(`spanTransformMap_commShift` for the span of `Y₁ ×_Z Y₂`). -/
instance transformOverMap_commShift {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z)
    (g₂ : Y₂ ⟶ Z) {M N : D B S hS (pullback g₁ g₂)} (w : M ⟶ N) :
    NatTrans.CommShift (transformOverMap g₁ g₂ w) ℤ :=
  spanTransformMap_commShift _ _ w

end FourierMukai.IntegralTransform
