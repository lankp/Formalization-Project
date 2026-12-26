/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.NonVacuity
public import FourierMukai.Perfectness.Characterization
public import FourierMukai.Statements.NonVacuity

/-!
# Non-vacuity for GL26 §3 over algebraic spaces

Every hypothesis-carrying notion of `FourierMukai/Perfectness/Affine.lean` and
`FourierMukai/Perfectness/Characterization.lean` is satisfiable.

* **Representatives exist**: over the spectrum of a field `k` (lying in the site), the base space
  has the representative `𝟙 : Spec k ⟶ Spec k` (`baseRepresentative`); every point of every
  space has one (`Representative.exists_represents`).
* **Quasi-compact quasi-separated spaces exist**: the base space over an affine `S`
  (`baseSpace_qcqs`, from AxiomMath's `isAbsolutelyQuasiSeparated_of_isAffineSpace`, Stacks 03JX,
  and `isQuasiCompactSpace_yoneda_of_isAffine`).
* **Every condition of Proposition 3.12 holds for the zero object**, which is perfect,
  pseudo-coherent and in `D^b_qc` (`conditions_of_isZero`); finite flat dimension holds for the
  zero object (`hasFiniteFlatDimension_of_isZero`).

The hypotheses of Lemmas 3.1 and 3.3 hold together over `Spec k`
(`FourierMukai.Examples.dbqc_push_representative_nonVacuity`,
`FourierMukai.Examples.dbqc_pull_representative_of_dbqc_tensorObj_push_nonVacuity`).

## Main definitions

* `FourierMukai.Perfectness.baseRepresentative`: the representative `𝟙 : Spec k ⟶ Spec k` of the
  base space over the spectrum of a field.

## Main results

* `FourierMukai.Perfectness.baseSpace_qcqs`: the base space over an affine scheme `S` is
  quasi-compact and quasi-separated.
* `FourierMukai.Perfectness.hasFiniteFlatDimension_of_isZero`: the zero object has finite flat
  dimension.
* `FourierMukai.Perfectness.isZero_sheafHomObj_of_isZero`: `R𝓗om(0, A) ≅ 0`: the internal Hom out
  of a zero object vanishes (`R𝓗om(0, -)` is right adjoint to `- ⊗^L 0 ≅ 0`).
* `FourierMukai.Perfectness.conditions_of_isZero`: every condition of Proposition 3.12 holds for a
  zero object: which is perfect, pseudo-coherent and lies in `D^b_qc(X)`.

## References

* [GL26] Proposition 3.12.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 03JX.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open scoped ZeroObject

namespace FourierMukai.Perfectness

open FourierMukai.AlgebraicSpace FourierMukai.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-! ### Representatives and quasi-separated spaces -/

/-- The representative `𝟙 : Spec k ⟶ Spec k` of the base space over the spectrum of a field. -/
def baseRepresentative (k : Type u) [Field k] (B : BigFppfSite.{u})
    (hk : B.Contains (Spec (.of k))) : Representative (AlgebraicSpace.baseSpace B (Spec (.of k)) hk)
      where
  carrier := k
  contained := hk
  toBase := 𝟙 _
  value := Over.homMk (𝟙 _)

/-- The base space over an affine scheme `S` is quasi-compact and quasi-separated. -/
theorem baseSpace_qcqs {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    [IsAffine S] :
    IsQuasiCompactSpace B S hS (AlgebraicSpace.baseSpace B S hS).1 ∧
      IsQuasiSeparatedSpace (AlgebraicSpace.baseSpace B S hS) :=
  ⟨isQuasiCompactSpace_yoneda_of_isAffine B S hS _ (inferInstanceAs (IsAffine S)),
    isAbsolutelyQuasiSeparated_of_isAffineSpace B S hS B.contains_terminal
      ⟨_, inferInstanceAs (IsAffine S), ⟨Iso.refl _⟩⟩⟩

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The zero object -/

section Zero

variable {X : AlgebraicSpaces B S hS} {E : D B S hS X}

/-- The zero object has finite flat dimension. -/
theorem hasFiniteFlatDimension_of_isZero (hE : IsZero E) : HasFiniteFlatDimension X E :=
  ⟨Dqc_of_isZero hE, fun A _ ↦ Dbqc_of_isZero (isZero_tensorObj_left hE A)⟩

/-- `R𝓗om(0, A) ≅ 0`: the internal Hom out of a zero object vanishes (`R𝓗om(0, -)` is right
adjoint to `- ⊗^L 0 ≅ 0`). -/
theorem isZero_sheafHomObj_of_isZero (hE : IsZero E) (A : D B S hS X) :
    IsZero (sheafHomObj E A) := by
  rw [IsZero.iff_id_eq_zero]
  apply ((tensorSheafHomAdj E).homEquiv _ _).symm.injective
  exact (isZero_tensorObj_right _ hE).eq_of_src _ _

/-- **Every condition of Proposition 3.12 holds for a zero object**, which is perfect,
pseudo-coherent and lies in `D^b_qc(X)`. -/
theorem conditions_of_isZero (hE : IsZero E) :
    Perf X E ∧ AlgebraicSpace.IsPseudoCoherent X E ∧ Dbqc X E ∧ HasFiniteFlatDimension X E ∧
      TensorPointBounded X E ∧ FibreBounded X E ∧ FibreBoundedSome X E ∧
      FibreBoundedClosed X E ∧ FibreBoundedSomeClosed X E ∧ HomBounded X E ∧
      HomPointBounded X E ∧ FibreUniformlyBoundedBelow X E := by
  have hF : FibreBounded X E := fun x ↦ Dbqc_of_isZero (isZero_pull_obj x.hom hE)
  exact ⟨Perf_of_isZero hE, IsPseudoCoherent_of_isZero hE, Dbqc_of_isZero hE,
    hasFiniteFlatDimension_of_isZero hE,
    fun x ↦ Dbqc_of_isZero (isZero_tensorObj_left hE _), hF, fibreBoundedSome_of_fibreBounded hF,
    fibreBoundedClosed_of_fibreBounded hF, fibreBoundedSomeClosed_of_fibreBoundedSome
        (fibreBoundedSome_of_fibreBounded hF),
    fun A _ ↦ Dbqc_of_isZero (isZero_sheafHomObj_of_isZero hE A),
    fun x ↦ Dbqc_of_isZero (isZero_sheafHomObj_of_isZero hE _),
    ⟨0, fun x ↦ (DerivedCategory.isGE_iff _ 0).2 fun i _ ↦
      (DerivedCategory.homologyFunctor _ i).map_isZero (isZero_pull_obj x.hom hE)⟩⟩

end Zero

end FourierMukai.Perfectness
