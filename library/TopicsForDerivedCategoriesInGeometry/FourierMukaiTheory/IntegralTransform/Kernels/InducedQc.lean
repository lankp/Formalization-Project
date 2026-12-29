/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.Transform
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Basic
public import TriangulatedCategories.ObjectPropertyLiftShift

/-!
# GL26 Definition C.3 as printed: `Φ_w` on `D_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
Appendix C (`sec:cmp`), **Definition C.3** (`cmp:def:induced`): let `f_i : Y_i ⟶ S` be proper
flat morphisms of Noetherian algebraic spaces and `p_i : Y₁ ×_S Y₂ ⟶ Y_i` the projections.  A
morphism `w : M ⟶ N` in `D_qc(Y₁ ×_S Y₂)` induces a 2-morphism `Φ_w : Φ_M ⇒ Φ_N` in `Triang` with
components `(Φ_w)_A = R(p₂)_*(L(p₁)^*A ⊗^L w)`, `A ∈ D_qc(Y₁)`.

## Main definitions

* `transformOverQc`: `Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)` for `K ∈ D_qc(Y₁ ×_S Y₂)` and `f₁` proper, the
  lift of `transformOver f₁ f₂ K` (definitionally `BaseChange.transform`, which shows
  that it preserves `D_qc`); it commutes with the shifts (Mathlib's
  `ObjectProperty.commShiftLift`).
* `transformOverMapQc`: **Definition C.3** as printed, `Φ_w : Φ_M ⟶ Φ_N` on `D_qc`, with the
  components of `transformOverMap` (`transformOverMapQc_app_hom`).

## Main results

* `commShift_transformOverMapQc`: `Φ_w` commutes with the shifts, i.e. is a 2-morphism of
  `Triang` (GL26 Definition B.6).

## Implementation notes

`transformOverMap`
(`FourierMukaiTheory/IntegralTransform/Kernels/Induced/Defs.lean`) is the general form:
any morphisms, on all of `D(𝒪)`.  The restriction to `D_qc` keeps the components; it commutes with
the shifts because its whiskering by the fully faithful inclusion `D_qc(Y₂) ⊆ D(𝒪_{Y₂})` is
`transformOverMap` whiskered by `D_qc(Y₁) ⊆ D(𝒪_{Y₁})`, up to the identity isomorphisms
`liftCompιIso` (`ObjectProperty.commShift_preimage_whiskeringRight`).  The hypotheses "`S`
Noetherian", "`f_i` flat" and "`f₂` proper" of the definition are not used; `f₁` proper gives `p₂`
quasi-compact and quasi-separated, so that `R(p₂)_*` preserves `D_qc`.

The proof uses Stacks 08F4, 08F5, 08FA (1) (through `BaseChange.transform`).

## References

* [GL26] Definitions B.6 and C.3.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08F4, 08F5, 08FA.

## Tags

Fourier–Mukai transform, kernel, natural transformation, triangulated category
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- `Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)` for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` and `f₁` proper: the lift of
`transformOver f₁ f₂ K` to `D_qc`.  An abbreviation, so that the shift structure and the
isomorphisms of `ObjectProperty.lift` apply. -/
abbrev transformOverQc (hf₁ : IsProperHom f₁) (K : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory :=
  (Dqc Y₂).lift ((Dqc Y₁).ι ⋙ transformOver f₁ f₂ K.obj) fun A ↦
    ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
      (isQuasiCompact_of_isProper (BaseChange.isProperHom_snd hf₁))
      (isQuasiSeparated_of_isProper (BaseChange.isProperHom_snd hf₁)) K).obj A).property

/-- `Φ_K` on `D_qc` commutes with the shifts: the lift of
`(D_qc(Y₁) ⊆ D(𝒪_{Y₁})) ⋙ transformOver f₁ f₂ K` (Mathlib's
`ObjectProperty.commShiftLift`, with `instCommShiftTransformOver`). -/
instance instCommShiftTransformOverQc [(Dqc Y₁).IsStableUnderShift ℤ]
    [(Dqc Y₂).IsStableUnderShift ℤ] (hf₁ : IsProperHom f₁)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    (transformOverQc f₁ f₂ hf₁ K).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

/-- **Definition C.3** (`cmp:def:induced`).  Let `f_i : Y_i ⟶ S'` be proper flat morphisms of
Noetherian algebraic spaces.  A morphism `w : M ⟶ N` in `D_qc(Y₁ ×_{S'} Y₂)` induces the
2-morphism `Φ_w : Φ_M ⟶ Φ_N` of functors `D_qc(Y₁) ⥤ D_qc(Y₂)` with components
`(Φ_w)_A = R(p₂)_*(L(p₁)^*A ⊗^L w)` (`transformOverMapQc_app_hom`); it commutes with the shifts
(`commShift_transformOverMapQc`).  The construction uses only that `f₁` is proper; the other
hypotheses are those of the definition.

Source statement: Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic spaces
for $i=1,2$. Denote by $p_i\colon Y_1\times_S Y_2 \to Y_i$ the canonical projection for $i=1,2$. A
morphism $w\colon M\to N$ in $D_{\operatorname{qc}}(Y_1\times_S Y_2)$ induces a $2$-morphism
$\Phi_w\colon\Phi_M\Rightarrow\Phi_N$ in $\mathbf{Triang}$ with components \begin{displaymath}
(\Phi_w)_A=\mathbf{R}(p_2)_\ast(\mathbf{L}(p_1)^\ast A\otimes^{\mathbf{L}}w),\qquad A\in
D_{\operatorname{qc}}(Y_1). \end{displaymath} A $2$-morphism $\Phi_M\Rightarrow\Phi_N$ is
\textbf{induced by a morphism of kernels} if it is of the form $\Phi_w$. -/
@[paper GL26 "cmp:def:induced"]
def transformOverMapQc (_hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (_hfl₁ : IsFlatHom f₁) (_hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    {M N : (Dqc (pullback f₁ f₂)).FullSubcategory} (w : M ⟶ N) :
    transformOverQc f₁ f₂ hf₁ M ⟶ transformOverQc f₁ f₂ hf₁ N where
  app A := ObjectProperty.homMk ((transformOverMap f₁ f₂ w.hom).app A.obj)
  naturality _ _ φ := ObjectProperty.hom_ext _ ((transformOverMap f₁ f₂ w.hom).naturality φ.hom)

/-- The components of `Φ_w` on `D_qc` are those of `transformOverMap`:
`(Φ_w)_A = R(p₂)_*(L(p₁)^*A ⊗^L w)` (`transformOverMap_app`). -/
@[simp]
theorem transformOverMapQc_app_hom
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {M N : (Dqc (pullback f₁ f₂)).FullSubcategory}
    (w : M ⟶ N) (A : (Dqc Y₁).FullSubcategory) :
    ((transformOverMapQc f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ w).app A).hom =
      (transformOverMap f₁ f₂ w.hom).app A.obj :=
  rfl

/-- **Definition C.3** (`cmp:def:induced`), the clause "`Φ_w` is a 2-morphism in `Triang`": the
restriction of `Φ_w` to `D_qc` commutes with the shifts.  Its whiskering by the fully faithful
inclusion `D_qc(Y₂) ⊆ D(𝒪_{Y₂})` is `transformOverMap` (which commutes with the shifts,
`transformOverMap_commShift`) whiskered by `D_qc(Y₁) ⊆ D(𝒪_{Y₁})`. -/
theorem commShift_transformOverMapQc [(Dqc Y₁).IsStableUnderShift ℤ]
    [(Dqc Y₂).IsStableUnderShift ℤ]
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {M N : (Dqc (pullback f₁ f₂)).FullSubcategory}
    (w : M ⟶ N) :
    NatTrans.CommShift (transformOverMapQc f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ w) ℤ := by
  have h : transformOverMapQc f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ w =
      ((Dqc Y₂).fullyFaithfulι.whiskeringRight _).preimage (((Dqc Y₂).liftCompιIso _ _).hom ≫
        Functor.whiskerLeft (Dqc Y₁).ι (transformOverMap f₁ f₂ w.hom) ≫
          ((Dqc Y₂).liftCompιIso _ _).inv) := by
    ext A
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hM (A : (Dqc Y₁).FullSubcategory) :
      Dqc Y₂ (((Dqc Y₁).ι ⋙ transformOver f₁ f₂ M.obj).obj A) :=
    ((transformOverQc f₁ f₂ hf₁ M).obj A).property
  have hN (A : (Dqc Y₁).FullSubcategory) :
      Dqc Y₂ (((Dqc Y₁).ι ⋙ transformOver f₁ f₂ N.obj).obj A) :=
    ((transformOverQc f₁ f₂ hf₁ N).obj A).property
  have : NatTrans.CommShift ((Dqc Y₂).liftCompιIso _ hM).hom ℤ := inferInstance
  have : NatTrans.CommShift ((Dqc Y₂).liftCompιIso _ hN).inv ℤ := inferInstance
  have : NatTrans.CommShift
      (Functor.whiskerLeft (Dqc Y₁).ι (transformOverMap f₁ f₂ w.hom)) ℤ := inferInstance
  rw [h]
  exact ObjectProperty.commShift_preimage_whiskeringRight _

end DCAG.IntegralTransform
