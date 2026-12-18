/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.BaseChange.Properness.PreservesPerfect

/-!
# GL26 Proposition 6.2 (`prop:stacky_all_coincide`) over algebraic spaces: what is proved

Guisado Villalgordo–Lank (GL26), §6 (`sec:properness`), **Proposition 6.2**
(`prop:stacky_all_coincide`): let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces
and `E ∈ D^-_coh(Y)`.  Then `E` is `f`-perfect iff it is `f`-quasi-perfect, and in that case `E` has
bounded cohomology.  Moreover, if `f : Y ⟶ X` is any morphism of quasi-compact quasi-separated
algebraic spaces and `E ∈ D_qc(Y)` is pseudo-coherent, bounded above and `f`-quasi-perfect, then `E`
is `f`-perfect.  Both parts are proved in `FourierMukai/BaseChange/Properness/Converse.lean`
(`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`, `isRelativelyPerfect_of_isQuasiPerfect`).

## What is proved

* `isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect`: **`f`-perfect ⇒
  `f`-quasi-perfect, and then `E` is bounded** (`E ∈ D^b_coh(Y)`), from Proposition 3.12, (3) ⇒ (1)
  (`SpacesVerified.perf_of_tensorPointBounded`) through Lemma 5.7, exactly as GL26 argues:
  `E ∈ D^-_coh(Y)` is pseudo-coherent (Stacks 08IK), and an `f`-perfect object lies in `D^b_qc(Y)`
  (Remark 4.2 (1)).
* `isPseudoCoherent_of_dminusCoh`, `dqc_of_dminusCoh`: on a Noetherian space, `D^-_coh ⊆ D_qc` and
  every object of `D^-_coh` is pseudo-coherent (Stacks 08IK); `dminusCoh_of_isPseudoCoherent`:
  the converse.

## The converse

**`f`-quasi-perfect ⇒ `f`-perfect** is proved in `FourierMukai/BaseChange/Properness/Converse.lean`:
the last claim (`isRelativelyPerfect_of_isQuasiPerfect`), from Theorem 5.18
(`thm:adjoint_dqc_for_f-quasi-perfect`), Lemma 5.10 and Lemma 6.1, and its special case
`isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh`; the first part is
`isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`.

## Hypotheses

* Uses Proposition 3.12, (3) ⇒ (1) (as Lemma 5.7 does) and AxiomMath theorems.
* `E ∈ D^-_coh(Y)` is `DminusCoh Y E` (bounded above, all cohomology sheaves quasi-coherent and
  coherent); "bounded cohomology" is `DbCoh Y E` (`D^b_qc` and pseudo-coherent), which on a
  Noetherian space is `D^b_coh` (Stacks 08IK, `derivedCategoryBBounded_isCoherent_iff`).

## Assumptions

Those of `isQuasiPerfect_of_isRelativelyPerfect`
(`FourierMukai/BaseChange/Properness/PreservesPerfect.lean`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DerivedCategoryB

namespace RelativeFM.Spaces.Properness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Perfectness
open RelativeFM.Spaces.RelPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `D^-_coh(Y) ⊆ D_qc(Y)`: coherent modules are quasi-coherent. -/
theorem dqc_of_dminusCoh {Y : AlgebraicSpaces B S hS} {E : D B S hS Y} (hE : DminusCoh Y E) :
    Dqc Y E := fun i => (hE.2 i).1

/-- **Stacks 08IK**: on a Noetherian algebraic space every object of `D^-_coh` is
pseudo-coherent. -/
theorem isPseudoCoherent_of_dminusCoh
    (hZ : B.Contains (⊤_ Scheme.{u})) {Y : AlgebraicSpaces B S hS} (hY : IsNoetherianSpace hZ Y)
    {E : D B S hS Y} (hE : DminusCoh Y E) : IsPseudoCoherent Y E :=
  (Space.isPseudoCoherent_iff_isCoherent_homology hZ Y hY ⟨E, dqc_of_dminusCoh hE⟩).2
    ⟨hE.1, fun i =>
      { toIsQuasicoherentOnSite := (hE.2 i).1, toIsCoherentOnSite := (hE.2 i).2 }⟩

/-- **Stacks 08IK**, the converse: on a Noetherian algebraic space a pseudo-coherent object of
`D_qc` lies in `D^-_coh`. -/
theorem dminusCoh_of_isPseudoCoherent
    (hZ : B.Contains (⊤_ Scheme.{u})) {Y : AlgebraicSpaces B S hS} (hY : IsNoetherianSpace hZ Y)
    {E : D B S hS Y} (hEq : Dqc Y E) (hE : IsPseudoCoherent Y E) : DminusCoh Y E :=
  have h := (AlgebraicGeometry.Space.isPseudoCoherent_iff_isCoherent_homology hZ Y hY ⟨E, hEq⟩).1 hE
  ⟨h.1, fun i => ⟨(h.2 i).toIsQuasicoherentOnSite, (h.2 i).toIsCoherentOnSite⟩⟩

/-- **Proposition 6.2** (`prop:stacky_all_coincide`), **forward implication and boundedness**, from
Proposition 3.12, (3) ⇒ (1): for a proper morphism `f : Y ⟶ X` of Noetherian algebraic spaces and an
`f`-perfect `E ∈ D^-_coh(Y)`, `E` is `f`-quasi-perfect and has bounded cohomology
(`E ∈ D^b_coh(Y)`).  GL26's argument: `E` is pseudo-coherent (Stacks 08IK) and Lemma 5.7 applies; an
`f`-perfect object is bounded (Remark 4.2 (1)).  The converse is
`isRelativelyPerfect_of_isQuasiPerfect_of_dminusCoh`
(`FourierMukai/BaseChange/Properness/Converse.lean`). -/
theorem isQuasiPerfect_and_dbCoh_of_isRelativelyPerfect (hZ : B.Contains
    (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hX : IsNoetherianSpace hZ X)
    (hY : IsNoetherianSpace hZ Y) (hf : IsProperHom f) {E : D B S hS Y} (hE : DminusCoh Y E)
    (hrp : IsRelativelyPerfect f E) : IsQuasiPerfect f E ∧ DbCoh Y E := by
  have hpc := isPseudoCoherent_of_dminusCoh hZ hY hE
  exact ⟨isQuasiPerfect_of_isRelativelyPerfect
      hZ f hX hY hf hpc hrp,
    dbqc_of_isRelativelyPerfect f hrp, hpc⟩

end RelativeFM.Spaces.Properness
