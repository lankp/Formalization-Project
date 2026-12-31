/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# The common hypotheses on a kernel: the zero kernel over an affine base

Over an affine, locally Noetherian base, identity morphisms and the zero kernel satisfy together the
hypotheses of the statements on the locus of an integral transform; the identity functor is fully
faithful, and an equivalence, on every full subcategory.

## Main results

* `DCAG.Examples.fullyFaithfulOn_id`: non-vacuity of `FullyFaithfulOn`.
* `DCAG.Examples.fFOrEquivOn_id`: non-vacuity of `FFOrEquivOn`: both readings.
* `DCAG.Examples.dqc_and_dbCoh_and_isRelPerfOver_of_isZero`: the kernel hypotheses are
  satisfiable: a zero object of `D(Y₁ ×_{S'} Y₂)` lies in `D_qc` and `D^b_coh`, is pseudocoherent
  and is relatively perfect over each `Y_i`.
* `DCAG.Examples.setup_hypotheses_satisfiable`: proper flat morphisms of Noetherian spaces and a
  pseudo-coherent kernel in `D_qc`, relatively perfect over both factors, exist together.  These are
  the hypotheses common to the statements listed in
  `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Statements.lean`.

## References

* [GL26] Theorem 1.7, Setup 2.20.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace
open DCAG.CategoricalPreliminaries DCAG.Openness DCAG.RelativelyPerfect

attribute [local instance 10000] HasDerivedCategory.standard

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
  ⟨dqc_of_isZero hK, isPseudoCoherent_of_isZero hK, dbCoh_of_isZero hK,
    isRelativelyPerfect_of_isZero _ hK, isRelativelyPerfect_of_isZero _ hK⟩

end

section

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (B S hS)

/-- **The common hypotheses on the morphisms and on the kernel are jointly satisfiable**: over an
affine, locally Noetherian base scheme `S`, take `S' = Y₁ = Y₂ = T` the base space, which is
Noetherian, `f₁ = f₂ = t = 𝟙`, which is proper, flat, of finite type and quasi-affine, and `K = 0`,
which is pseudo-coherent, in `D^b_coh`, and relatively perfect over `Y₁` and `Y₂`.  These are the
hypotheses of the statements listed in
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Statements.lean`, except for that
on elliptic fibrations ([GL26, Theorem 1.7]; see
`FourierMukaiTheory/Examples/EllipticFibration/PlaneCubic.lean`.) -/
theorem setup_hypotheses_satisfiable
    [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherianSpace (baseSpace B S hS) ∧ IsProperHom (𝟙 (baseSpace B S hS)) ∧
      IsFlatHom (𝟙 (baseSpace B S hS)) ∧ IsFiniteTypeHom (𝟙 (baseSpace B S hS)) ∧
      IsQuasiAffineHom (𝟙 (baseSpace B S hS)) ∧
      ∀ K : D B S hS (pullback (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS))), IsZero K →
        Dqc _ K ∧ IsPseudoCoherent _ K ∧ DbCoh _ K ∧
          IsRelPerfOverFst (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) K ∧
          IsRelPerfOverSnd (𝟙 (baseSpace B S hS)) (𝟙 (baseSpace B S hS)) K :=
  ⟨isNoetherianSpace_baseSpace B S hS, isProperHom_id _,
    isFlatHom_id _, (isProperHom_id _).2.1,
    isQuasiAffineHom_id _, fun _ hK ↦ dqc_and_dbCoh_and_isRelPerfOver_of_isZero _ _ hK⟩

/-- The witness over `Spec k` for a field `k` (whose spectrum lies in the site). -/
example (k : Type u) [Field k] (B : BigFppfSite.{u}) (hk : B.Contains (Spec (.of k)))
    :
    IsNoetherianSpace (baseSpace B _ hk) ∧ IsProperHom (𝟙 (baseSpace B _ hk)) ∧
      IsFlatHom (𝟙 (baseSpace B _ hk)) :=
  let h := setup_hypotheses_satisfiable B _ hk
  ⟨h.1, h.2.1, h.2.2.1⟩

end

end DCAG.Examples
