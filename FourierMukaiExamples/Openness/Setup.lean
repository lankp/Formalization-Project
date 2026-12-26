/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Statements.NonVacuity

/-!
# The common hypotheses on a kernel: the zero kernel over an affine base

Over an affine, locally Noetherian base, identity morphisms and the zero kernel satisfy together the
hypotheses of the statements on the locus of an integral transform; the identity functor is fully
faithful, and an equivalence, on every full subcategory.
-/

universe u

namespace FourierMukai.Examples

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace
open FourierMukai.CategoricalPreliminaries FourierMukai.Openness FourierMukai.RelativelyPerfect

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

section

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- **Non-vacuity of `FullyFaithfulOn`**. -/
theorem fullyFaithfulOn_id
    (P : ObjectProperty C) : FullyFaithfulOn P P (𝟭 C) :=
  (isEquivalenceOn_id P).fullyFaithfulOn

/-- **Non-vacuity of `FFOrEquivOn`**, both readings. -/
theorem fFOrEquivOn_id (equiv : Bool)
    (P : ObjectProperty C) :
    FFOrEquivOn equiv P P (𝟭 C) := by
  cases equiv
  · exact fullyFaithfulOn_id P
  · exact isEquivalenceOn_id P

end

section

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **The kernel hypotheses are satisfiable**: a zero object of `D(Y₁ ×_{S'} Y₂)` lies in
`D_qc` and `D^b_coh`, is pseudocoherent and is relatively perfect over each `Y_i`. -/
theorem dqc_and_dbCoh_and_isRelPerfOver_of_isZero
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') {K : D B S hS (pullback f₁ f₂)} (hK : IsZero K) :
    Dqc _ K ∧ IsPseudoCoherent _ K ∧ DbCoh _ K ∧ IsRelPerfOverFst f₁ f₂ K ∧
      IsRelPerfOverSnd f₁ f₂ K :=
  ⟨Dqc_of_isZero hK, IsPseudoCoherent_of_isZero hK, DbCoh_of_isZero hK,
    isRelativelyPerfect_of_isZero _ hK, isRelativelyPerfect_of_isZero _ hK⟩

end

section

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (B S hS)

/-- **All hypotheses of the statements listed in `FourierMukai/Statements.lean` are jointly
satisfiable**: over an affine, locally Noetherian base scheme `S`, take `S' = Y₁ = Y₂ = T` the base
space, `f₁ = f₂ = t = 𝟙` and `K = 0`. -/
theorem setup_hypotheses_satisfiable
    (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherianSpace hZ (baseSpace B S hS) ∧ IsProperHom (𝟙 (baseSpace B S hS)) ∧
      IsFlatHom (𝟙 (baseSpace B S hS)) ∧ IsFiniteTypeHom (𝟙 (baseSpace B S hS)) ∧
      IsQuasiAffineHom (𝟙 (baseSpace B S hS)) ∧
      ∀ K : D B S hS (pullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))), IsZero K →
        Dqc _ K ∧ IsPseudoCoherent _ K ∧ DbCoh _ K ∧
          IsRelPerfOverFst (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) K ∧
          IsRelPerfOverSnd (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) K :=
  ⟨isNoetherianSpace_baseSpace B S hS hZ, isProperHom_id _,
    isFlatHom_id _, (isProperHom_id _).2.1,
    isQuasiAffineHom_id _, fun _ hK => dqc_and_dbCoh_and_isRelPerfOver_of_isZero _ _ hK⟩

/-- The witness over `Spec k` for a field `k` (whose spectrum lies in the site). -/
example (k : Type u) [Field k] (B : BigFppfSite.{u}) (hk : B.Contains (Spec (.of k)))
    (hZ : B.Contains (⊤_ Scheme.{u})) :
    IsNoetherianSpace hZ (baseSpace B _ hk) ∧ IsProperHom (𝟙 (baseSpace B _ hk)) ∧
      IsFlatHom (𝟙 (baseSpace B _ hk)) :=
  let h := setup_hypotheses_satisfiable B _ hk hZ
  ⟨h.1, h.2.1, h.2.2.1⟩

end

end FourierMukai.Examples
