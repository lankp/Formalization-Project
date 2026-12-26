/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.InternalHom.Defs
import FourierMukai.Duality.Defs
import FourierMukai.IntegralTransform.Kernels.Defs

/-!
# Integral transforms on `D_qc` and the kernels of their adjoints

The vocabulary on the adjoints of integral transforms of the results of [GL26] stated in
`Preprints/`.  It holds definitions only; their API is in
`FourierMukai/BaseChange/Adjoints/Transform.lean` and
`FourierMukai/BaseChange/Adjoints/AdjointKernel.lean`, which import this file.

## Main definitions

* `FourierMukai.BaseChange.transform`: the integral transform as a functor
  `D_qc(Y₁) ⥤ D_qc(Y₂)`.
* `FourierMukai.BaseChange.rightAdjointKernel`,
  `FourierMukai.BaseChange.leftAdjointKernel`: the kernels `K^r` and `K^ℓ`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace

open FourierMukai.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Transform

variable {Z Y₁ Y₂ : AlgebraicSpaces B S hS} (p₁ : Z ⟶ Y₁) (p₂ : Z ⟶ Y₂)

/-- **The integral transform** `Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)`, `E ↦ R(p₂)_*(L(p₁)^*E ⊗^L K)`, of a
kernel `K ∈ D_qc(Z)` on a span `p₁ : Z ⟶ Y₁`, `p₂ : Z ⟶ Y₂` (GL26 Setup 2.20,
`setup:fm_cube_pullback`).  It is the lift to `D_qc` of the functor
`spanTransform p₁ p₂ K` on `D(𝒪_{Y₁})`.  For the projections of `Y₁ ×_{S'} Y₂` this functor is
`transformOver f₁ f₂ K`, and the isomorphism is `Equivalence.transformDqcIso`
(`FourierMukai/Equivalence/Induced.lean`). -/
def transform (hp₂qc : IsQuasiCompact B S hS p₂.hom) (hp₂qs : IsQuasiSeparated B S hS p₂.hom)
    (K : (Dqc Z).FullSubcategory) : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory :=
  pullQc p₁ ⋙ tensorQcRight K ⋙ pushQc p₂ hp₂qc hp₂qs

end Transform

/-- **The right-adjoint kernel** `K^r := 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` of GL26 Proposition 9.3 (1)
(`eq:right_adj_kernel`), for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` and `p₂ = pullback.snd f₁ f₂`.  The definition
has `p₂^×`, the right adjoint of `R(p₂)_*`, in place of `p₂^!`; for proper `p₂` the two agree
(Lemma 2.22, `lem:neeman187`).  `𝐑𝓗om` is computed with the coherator `adjZ` (Lemma 2.11). -/
abbrev rightAdjointKernel
    {hZ : B.Contains (⊤_ Scheme.{u})} {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hp : IsQcqsHom hZ (pullback.snd f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) (K : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    (Dqc (pullback f₁ f₂)).FullSubcategory :=
  (qcHom adjZ K).obj ((upperTimes (pullback.snd f₁ f₂) hp).obj
    (IntegralTransform.structureQcObj Y₂))

/-- **The left-adjoint kernel** `K^ℓ := 𝐑𝓗om(K, p₁^!𝒪_{Y₁})` of GL26 Lemma 9.5
(`eq:left_adj_kernel`), for `p₁ = pullback.fst f₁ f₂`.  The definition has `p₁^×` in place of
`p₁^!`; for proper `p₁` the two agree (Lemma 2.22, `lem:neeman187`). -/
abbrev leftAdjointKernel
    {hZ : B.Contains (⊤_ Scheme.{u})} {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hp : IsQcqsHom hZ (pullback.fst f₁ f₂))
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) (K : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    (Dqc (pullback f₁ f₂)).FullSubcategory :=
  (qcHom adjZ K).obj ((upperTimes (pullback.fst f₁ f₂) hp).obj
    (IntegralTransform.structureQcObj Y₁))

end FourierMukai.BaseChange
