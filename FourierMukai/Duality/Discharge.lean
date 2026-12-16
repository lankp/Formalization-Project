/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Duality.Basic
import FourierMukai.Duality.NonVacuity
import FourierMukai.Duality.ProperShriek
import FourierMukai.Mates.Qcqs
import FourierMukaiSpaces
import FourierMukai.AlgebraicSpace.DqcFunctors
import FourierMukai.BaseChange.Properness.Inputs
import FourierMukai.WeakApproximability.AlgebraicSpace.ElementaryDistinguishedSquare
import FourierMukai.Statements.Discharge
import FourierMukai.AlgebraicSpace.Supported.Discharge
import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.QcqsCompactGeneration
import StacksFrontier.AlgebraicGeometry.Spaces.SeparationCancellation

/-!
# Duality for algebraic spaces, unconditional: GL26 Lemma 2.22

Guisado Villalgordo–Lank (GL26), §2.4 (`sec:duality`).  **Lemma 2.22** (`lem:neeman187`) with every
input proved: `Spaces.Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom`; for a proper
1-morphism `f` of `(Sp/S)_{Noeth,sep,fp}` and any Nagata compactification `c` of `f`, `f^× ≅ f^!` on
`D_qc`.  Its statement is that of
`Spaces.Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom`.  Non-vacuity:
`nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable_unconditional`.

## Main results

* `Spaces.Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom`: Lemma 2.22 (`lem:neeman187`).
* `nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable_unconditional`: Non-vacuity of Lemma
  2.22.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS}

/-! ### Lemma 2.22 -/

variable (B S hS) in
/-- **Non-vacuity of Lemma 2.22**, unconditional: over an affine, locally Noetherian base scheme
`S`, the identity of the base space is a proper 1-morphism of `(Sp/S)_{Noeth,sep,fp}` with a
Nagata compactification (`Spaces.Duality.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable`
with its inputs
proved). -/
theorem nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable_unconditional (hZ : B.Contains
    (⊤_ Scheme.{u}))
    [IsAffine S] [IsLocallyNoetherian S] :
    IsNoethSepFpHom hZ (𝟙 (baseSpace B S hS)) ∧ Statements.IsProperHom (𝟙 (baseSpace B S hS)) ∧
      Nonempty (Compactification (𝟙 (baseSpace B S hS))) :=
  Duality.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable B S hS (tag06LT B S hS)
      (isQuasiCompactOfIsIso B S hS)
    (universallyClosedOfIsIso B S hS) (affineQuasiSeparated B S hS) hZ

end RelativeFM.SpacesVerified
