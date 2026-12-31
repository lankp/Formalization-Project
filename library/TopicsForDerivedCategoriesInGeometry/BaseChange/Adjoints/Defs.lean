/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import TopicsForDerivedCategoriesInGeometry.Duality.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs

/-!
# Integral transforms on `D_qc` and the kernels of their adjoints

The integral transform `Φ_K` of a kernel `K` on a span of algebraic spaces, as a functor on `D_qc`,
and the kernels `K^r` and `K^ℓ` of its right and left adjoints ([GL26, §9]).  The file holds
definitions only; their API is in
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/BaseChange/Adjoints/Transform.lean`
and
`FourierMukaiTheory/BaseChange/Adjoints/AdjointKernel.lean`, which import this file.

## Main definitions

* `DCAG.BaseChange.transform`: the integral transform as a functor
  `D_qc(Y₁) ⥤ D_qc(Y₂)`.
* `DCAG.BaseChange.rightAdjointKernel`,
  `DCAG.BaseChange.leftAdjointKernel`: the kernels `K^r` and `K^ℓ`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace

open DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Transform

variable {Z Y₁ Y₂ : AlgebraicSpaces B S hS} (p₁ : Z ⟶ Y₁) (p₂ : Z ⟶ Y₂)

/-- **The integral transform** `Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)`, `E ↦ R(p₂)_*(L(p₁)^*E ⊗^L K)`, of a
kernel `K ∈ D_qc(Z)` on a span `p₁ : Z ⟶ Y₁`, `p₂ : Z ⟶ Y₂` ([GL26, §2]).  It is the lift to
`D_qc` of the functor
`spanTransform p₁ p₂ K` on `D(𝒪_{Y₁})`.  For the projections of `Y₁ ×_{S'} Y₂` this functor is
`transformOver f₁ f₂ K`, and the isomorphism is `Equivalence.transformDqcIso`
(`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Equivalence/Induced.lean`). -/
def transform (hp₂qc : IsQuasiCompact B S hS p₂.hom) (hp₂qs : IsQuasiSeparated B S hS p₂.hom)
    (K : (Dqc Z).FullSubcategory) : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory :=
  pullQc p₁ ⋙ tensorQcRight K ⋙ pushQc p₂ hp₂qc hp₂qs

end Transform

/-- **The right-adjoint kernel** `K^r := 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` of GL26 Proposition 9.3 (1)
(`eq:right_adj_kernel`), for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` and `p₂ = pullback.snd f₁ f₂`.  The definition
has `p₂^×`, the right adjoint of `R(p₂)_*`, in place of `p₂^!`; for proper `p₂` the two agree
(`DCAG.Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom`, Lemma 2.22).  `𝐑𝓗om` is the
internal Hom of `D_qc`: the coherator `Q` of `adjZ` applied to `R𝓗om` (Lemma 2.11). -/
abbrev rightAdjointKernel
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hp : IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) (K : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    (Dqc (pullback f₁ f₂)).FullSubcategory :=
  (qcHom adjZ K).obj ((upperTimes (pullback.snd f₁ f₂) hp).obj
    (IntegralTransform.structureQcObj Y₂))

/-- **The left-adjoint kernel** `K^ℓ := 𝐑𝓗om(K, p₁^!𝒪_{Y₁})` of GL26 Lemma 9.5
(`eq:left_adj_kernel`), for `p₁ = pullback.fst f₁ f₂`.  The definition has `p₁^×` in place of
`p₁^!`; for proper `p₁` the two agree (Lemma 2.22, `lem:neeman187`). -/
abbrev leftAdjointKernel
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hp : IsQcqsHom (pullback.fst f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) (K : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    (Dqc (pullback f₁ f₂)).FullSubcategory :=
  (qcHom adjZ K).obj ((upperTimes (pullback.fst f₁ f₂) hp).obj
    (IntegralTransform.structureQcObj Y₁))

end DCAG.BaseChange
