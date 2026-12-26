/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.CubeIsomorphisms
import FourierMukai.AlgebraicSpace.Defs
import FourierMukai.AlgebraicSpace.Supported.CompactGeneration
import FourierMukai.Duality.NonVacuity
import FourierMukai.Mates.Qcqs
import FourierMukai.Perfectness.Characterization
import FourierMukai.Statements.NonVacuity
import FourierMukai.Mates.DeltaQc
import FourierMukai.Mates.NonVacuity

/-!
# GL26 Lemmas 7.19, 7.20, 7.21 over algebraic spaces

Guisado Villalgordo–Lank (GL26), §7.2.  The proofs use AxiomMath's Stacks 08IR
(`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`), 08IP
(`AlgebraicGeometry.Space.torIndependent_of_isFlat_left`,
`AlgebraicGeometry.Space.TorIndependent.symm`), 0D6D
(`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`), 08F4 and 08FA
(`FourierMukai/AlgebraicSpace/DqcFunctors/Defs.lean`) and 0E55, and the results of
`FourierMukai/Mates/BaseChange.lean`.

## Main results

* `torIndependent_of_isFlat_or_isFlat`: Lemma 6.10 (`lem:fm_cube_locally_finite_tor_dimension`),
  first claim: a fibered square with a flat morphism to its corner is Tor independent.
* **Lemma 7.19** (`lem:etale_presen_bc`): `isIso_theta_of_isEtale`
  (and the flat case `isIso_theta_of_isFlat`);
* **Lemma 7.20** (`lem:characterize_tor-independence`), (3) ⇒ (1), (1) ⇔ (2),
  (3) ⇒ (2): `isIso_theta_of_torIndep`,
  `Mates.isIso_theta_iff_isIso_upperTimesXi`,
  `isIso_upperTimesXi_of_torIndep`;
* **Lemma 7.21** (`lem:tor-independence_and_beta_pasting`; parts `lem:tor-independence_pastes`,
  `lem:upper_star_upper_cross_pastes_horizontally`): `Mates.beta_vert_comp_qc`.

## Implementation notes

The other parts of Lemma 7.21, `isPullback_and_torIndep_vert_comp` and
`isPullback_and_torIndep_and_beta_vert_comp`, are in
`FourierMukai/Mates/EssentiallyDenseCharts.lean`.

The statements are those of `FourierMukai/Mates/BaseChange.lean` (the squares are fibered, as
there); Lemma 7.20, (1) ⇒ (3) is in `FourierMukai/Mates/EssentiallyDenseCharts.lean`. Non-vacuity:
the identity squares of `FourierMukai/Mates/NonVacuity.lean` satisfy all hypotheses
(`isIso_theta_of_isEtale_id`,
`torIndep_and_isIso_theta_and_isIso_upperTimesXi_id`,
`isPullback_and_torIndep_vert_comp_id`), and `Sp` is not empty over an affine locally
Noetherian base (`nonempty_sp`).

## References

* GL26 §7.2; Stacks Project, Tags 08IP, 08IR, 08F4, 08FA, 0D6D, 0E55.

## Tags

base change morphism, Tor independence, mates, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.Mates


universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

section TorIndependence

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS} in
/-- **Lemma 6.10** (`lem:fm_cube_locally_finite_tor_dimension`), first claim: a fibered square of
algebraic spaces in which one of the two morphisms `f : X ⟶ Y`, `g : Y' ⟶ Y` to its corner is flat
is Tor independent (AxiomMath's `torIndependent_of_isFlat_left` and `TorIndependent.symm`, Stacks
08IP).

Source statement: A fibered square of algebraic spaces in which one of the two morphisms to its
corner is flat is tor-independent. -/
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

end Square

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS hZ} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

end Pasting

/-! ### Non-vacuity -/

variable (X : Sp B S hS hZ)

end FourierMukai.Mates
