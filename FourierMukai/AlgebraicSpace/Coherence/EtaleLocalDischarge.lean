/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.WeakApproximability.AlgebraicSpace.CoherenceDischarge
import FourierMukai.AlgebraicSpace.Conservative.NonVacuity
import FourierMukai.AlgebraicSpace.Coherence.NonVacuity

/-!
# Stacks 07UB for `D^+_coh` and `D^b_coh`, unconditional (piece P1 of GL26 Lemma 5.15)

The results of `FourierMukai/AlgebraicSpace/Coherence/EtaleLocal.lean` with all inputs proved:
`Spaces.Coherence.dplusCoh_pull_of_isFlat`, `Spaces.Coherence.dbCohH_pull_of_isFlat` (`Lt^*`
preserves `D^+_coh`, `D^b_coh` for `t` flat with locally Noetherian source) and
`Spaces.Coherence.dplusCoh_of_pull_chart`, `Spaces.Coherence.dbCohH_of_pull_chart` (they descend
along a surjective étale scheme chart of a locally Noetherian space).  Non-vacuity: the zero object
lies in `D^+_coh`, `D^b_coh` (`Spaces.Coherence.dplusCoh_of_isZero`, `dbCohH_of_isZero`, with
`Stacks.SheafOfModules.isCoherentOnSite_zero`), and the base space over a locally Noetherian affine
`S` is locally Noetherian (`hasEtaleLocalProperty_baseSpace`): `coherence_etaleLocal_nonVacuity`.

## Main results

* `Spaces.Coherence.dplusCoh_pull_of_isFlat`: Stacks 07UB for `D^+_coh`, pullback.
* `Spaces.Coherence.dbCohH_pull_of_isFlat`: Stacks 07UB for `D^b_coh`, pullback.
* `Spaces.Coherence.dplusCoh_of_pull_chart`: Stacks 07UB for `D^+_coh`, descent.
* `Spaces.Coherence.dbCohH_of_pull_chart`: Stacks 07UB for `D^b_coh`, descent.
* `coherence_etaleLocal_nonVacuity`: Non-vacuity.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Coherence

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open ZeroObject in
/-- **Non-vacuity**, unconditional: over an affine locally Noetherian base scheme `S`, the base
space is locally Noetherian, and `0` lies in `D^b_coh` and `D^+_coh` of every algebraic space. -/
theorem coherence_etaleLocal_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] (X : AlgebraicSpaces B S hS) :
    HasEtaleLocalProperty B S hS (baseSpace B S hS).1
        (fun W : Scheme.{u} => IsLocallyNoetherian W) ∧
      DbCohH X (0 : D B S hS X) ∧ DplusCoh X (0 : D B S hS X) :=
  ⟨hasEtaleLocalProperty_baseSpace (affineQuasiSeparated B S hS) hZ,
    dbCohH_of_isZero (isZero_zero _),
    dplusCoh_of_isZero (isZero_zero _)⟩

end RelativeFM.SpacesVerified
