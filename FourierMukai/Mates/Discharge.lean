/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Duality.Basic
import FourierMukai.Mates.BaseChange
import FourierMukai.Mates.DeltaQc
import FourierMukai.Mates.NonVacuity
import FourierMukai.Mates.Qcqs
import FourierMukaiSpaces
import FourierMukai.BaseChange.Discharge
import FourierMukai.AlgebraicSpace.DqcFunctors
import FourierMukai.Duality.Discharge
import FourierMukai.Statements.Discharge
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ProperFlatSingleDegreeRankLocus
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTorIndependentBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependenceComp

/-!
# GL26 Lemmas 7.19, 7.20, 7.21 over algebraic spaces, unconditional

Guisado Villalgordo–Lank (GL26), §7.2.  With AxiomMath's Stacks 08IR
(`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`), 08IP
(`AlgebraicGeometry.Space.torIndependent_of_isFlat_left`,
`AlgebraicGeometry.Space.TorIndependent.symm`), 0D6D
(`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`) and the discharges of 08F4,
08FA (`FourierMukai/AlgebraicSpace/DqcFunctors.lean`) and 0E55
(`FourierMukai/Duality/Discharge.lean`), the results of `FourierMukai/Mates/BaseChange.lean` hold
with no hypothesis beyond GL26's.

## Main results

* `torIndependent_of_isFlat_or_isFlat`: Lemma 6.10 (`lem:fm_cube_locally_finite_tor_dimension`),
  first claim: a fibered square with a flat morphism to its corner is Tor independent.
* **Lemma 7.19** (`lem:etale_presen_bc`): `isIso_theta_of_isEtale_unconditional`
  (and the flat case `isIso_theta_of_isFlat_unconditional`);
* **Lemma 7.20** (`lem:characterize_tor-independence`), (3) ⇒ (1), (1) ⇔ (2),
  (3) ⇒ (2): `isIso_theta_of_torIndep_unconditional`,
  `Spaces.Mates.isIso_theta_iff_isIso_upperTimesXi`,
  `isIso_upperTimesXi_of_torIndep_unconditional`;
* **Lemma 7.21** (`lem:tor-independence_and_beta_pasting`; parts `lem:tor-independence_pastes`,
  `lem:upper_star_upper_cross_pastes_horizontally`): `Spaces.Mates.beta_vert_comp_qc`.

## Implementation notes

The other parts of Lemma 7.21, `isPullback_and_torIndep_vert_comp_unconditional` and
`isPullback_and_torIndep_and_beta_vert_comp_unconditional`, are in
`FourierMukai/Mates/EssentiallyDenseCharts.lean`.

The statements are those of `FourierMukai/Mates/BaseChange.lean` (the squares are fibered, as
there); Lemma 7.20, (1) ⇒ (3) is not covered.  Non-vacuity (CLAUDE.md step 5): the identity squares
of `FourierMukai/Mates/NonVacuity.lean` satisfy all hypotheses
(`isIso_theta_of_isEtale_id_unconditional`,
`torIndep_and_isIso_theta_and_isIso_upperTimesXi_id_unconditional`,
`isPullback_and_torIndep_vert_comp_id_unconditional`), and `Sp` is not empty over an affine locally
Noetherian base (`nonempty_sp_unconditional`).

## References

* GL26 §7.2; Stacks Project, Tags 08IP, 08IR, 08F4, 08FA, 0D6D, 0E55.

## Tags

base change morphism, Tor independence, mates, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space RelativeFM.BaseChangeMates

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

section TorIndependence

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS} in
/-- **Lemma 6.10** (`lem:fm_cube_locally_finite_tor_dimension`), first claim, unconditional: a
fibered square of algebraic spaces in which one of the two morphisms `f : X ⟶ Y`, `g : Y' ⟶ Y`
to its corner is flat is Tor independent (AxiomMath's `torIndependent_of_isFlat_left` and
`TorIndependent.symm`, Stacks 08IP). -/
@[paper GL26 "lem:fm_cube_locally_finite_tor_dimension" "(first claim)"]
theorem torIndependent_of_isFlat_or_isFlat {X Y' Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y' ⟶ Y) (h : IsFlat B S hS f.hom ∨ IsFlat B S hS g.hom) :
    TorIndependent X.2 Y'.2 Y.2 f.hom g.hom :=
  h.elim (torIndependent_of_isFlat_left f g) fun hg =>
    TorIndependent.symm B S hS (torIndependent_of_isFlat_left g f hg)

end TorIndependence

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {hZ : B.Contains (⊤_ Scheme.{u})}

section Square

variable {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **Lemma 7.20, (3) ⇒ (1)** (`lem:characterize_tor-independence`), unconditional: for a
fibered Tor independent square of quasi-compact quasi-separated algebraic spaces, the `^*`-`_*`
base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of functors `D_qc(X) ⥤ D_qc(Z')` is an
isomorphism (`Spaces.Mates.isIso_theta_of_torIndep` with its inputs proved). -/
@[paper GL26 "lem:characterize_tor-independence" "(3) ⇒ (1)"]
theorem isIso_theta_of_torIndep_unconditional (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hTor : TorIndep p.hom q.hom) :
    IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback sq))
        :=
  isIso_theta_of_torIndep
    sq hTor

/-- **Lemma 7.19** (`lem:etale_presen_bc`), unconditional: for a
fibered square of quasi-compact quasi-separated algebraic spaces with `q` étale, the `^*`-`_*`
base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of functors `D_qc(X) ⥤ D_qc(Z')` is an
isomorphism.  GL26's proof: `q` is étale, hence flat (AxiomMath's `isFlat_of_isEtale`), so the
fibered square is tor-independent by Lemma 6.10 (`lem:fm_cube_locally_finite_tor_dimension`,
first claim, `torIndependent_of_isFlat_or_isFlat`), and `θ_□` is an isomorphism by Stacks 08IR
(`isIso_theta_of_torIndep_unconditional`). -/
@[paper GL26 "lem:etale_presen_bc"]
theorem isIso_theta_of_isEtale_unconditional (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hq : IsEtale B S hS q.hom.hom) :
    IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback sq))
        :=
  isIso_theta_of_torIndep_unconditional sq
    (torIndependent_of_isFlat_or_isFlat p.hom q.hom (Or.inr (isFlat_of_isEtale B S hS hq)))

/-- **Lemma 7.19, flat case**, unconditional: as `isIso_theta_of_isEtale_unconditional`, with `q`
flat (Lemma 6.10, first claim, and Stacks 08IR). -/
@[paper GL26 "lem:etale_presen_bc" "q flat"]
theorem isIso_theta_of_isFlat_unconditional (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hq : IsFlat B S hS q.hom.hom) :
    IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback sq))
        :=
  isIso_theta_of_torIndep_unconditional sq
    (torIndependent_of_isFlat_or_isFlat p.hom q.hom (Or.inr hq))

/-- **Lemma 7.20, (3) ⇒ (2)** (`lem:characterize_tor-independence`), unconditional: for a
fibered Tor independent square of quasi-compact quasi-separated algebraic spaces, `ξ_□` is an
isomorphism (`Spaces.Mates.isIso_upperTimesXi_of_torIndep` with its inputs proved). -/
@[paper GL26 "lem:characterize_tor-independence" "(3) ⇒ (2)"]
theorem isIso_upperTimesXi_of_torIndep_unconditional (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hTor : TorIndep p.hom q.hom) :
    IsIso ((dqcPullPushData hZ).xi (commSq_of_isPullback sq)
      (upperTimesAdj p)
      (upperTimesAdj p')) :=
  isIso_upperTimesXi_of_torIndep
    sq hTor

end Square

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS hZ} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

end Pasting

/-! ### Non-vacuity -/

/-- **`Sp` is not empty** over an affine, locally Noetherian base scheme (`Spaces.Mates.nonempty_sp`
with its input proved). -/
theorem nonempty_sp_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] : Nonempty (Sp B S hS hZ) :=
  nonempty_sp (affineQuasiSeparated B S hS) hZ

variable (X : Sp B S hS hZ)

/-- **Lemma 7.19 applies**, unconditional: the identity square on any object of `Sp`. -/
theorem isIso_theta_of_isEtale_id_unconditional :
    IsIso ((dqcPullPushData hZ).theta
      (commSq_of_isPullback (isPullback_id X))) :=
  isIso_theta_of_isEtale_id X

/-- **Lemma 7.20 applies**, unconditional: for the identity square on any object of `Sp`, (3)
holds, hence (1) and (2). -/
theorem torIndep_and_isIso_theta_and_isIso_upperTimesXi_id_unconditional :
    TorIndep (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom ∧
      IsIso ((dqcPullPushData hZ).theta
        (commSq_of_isPullback (isPullback_id X))) ∧
      IsIso ((dqcPullPushData hZ).xi
        (commSq_of_isPullback (isPullback_id X))
        (upperTimesAdj (𝟙 X))
        (upperTimesAdj (𝟙 X))) :=
  torIndep_and_isIso_theta_and_isIso_upperTimesXi_id X

end RelativeFM.SpacesVerified
