/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Coherence.EtaleLocal
import FourierMukai.AlgebraicSpace.Conservative.NonVacuity
import FourierMukai.Statements.NonVacuity
import FourierMukai.WeakApproximability.AlgebraicSpace.Coherence

/-!
# Non-vacuity of `FourierMukai/AlgebraicSpace/Coherence/`

For `FourierMukai/AlgebraicSpace/Coherence/EtaleLocal.lean` (Stacks
07UB for `D^+_coh`, `D^b_coh`; piece P1 of GL26 Lemma 5.15, `lem:upper_shriek_coherent_cohomology`).

* `dplusCoh_of_isZero`, `dbCohH_of_isZero`: the zero object lies in `D^+_coh(X)` and `D^b_coh(X)`
  for every algebraic space `X` (the zero module is coherent,
  `Stacks.SheafOfModules.isCoherentOnSite_zero`).
* `hasEtaleLocalProperty_baseSpace`: over a locally Noetherian affine base scheme the base
  space is locally Noetherian, the hypothesis on `V` and `Y` in `EtaleLocal.lean`.
* `coherence_etaleLocal_nonVacuity`: both statements together.
* Flat morphisms and étale scheme charts surjective on points exist: the identity is étale, and
  every quasi-compact algebraic space has an affine étale chart surjective on points
  (Stacks 03H6, `RelativelyPerfect.exists_affine_etale_chart`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Examples

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The zero object lies in `D^b_coh(X)`. -/
theorem dbCohH_of_isZero {X : AlgebraicSpaces B S hS}
    {E : D B S hS X} (hE : IsZero E) : DbCohH X E :=
  ⟨DerivedCategoryB.isBounded_of_isZero hE, fun n =>
    ⟨Dqc_of_isZero hE n, Stacks.SheafOfModules.isCoherentOnSite_zero (isZero_homology_of_isZero hE
      n)⟩⟩

/-- The zero object lies in `D^+_coh(X)`. -/
theorem dplusCoh_of_isZero {X : AlgebraicSpaces B S hS}
    {E : D B S hS X} (hE : IsZero E) : DplusCoh X E :=
  ⟨(dbCohH_of_isZero hE).1.1, (dbCohH_of_isZero hE).2⟩

/-- Over a locally Noetherian affine base scheme, the base space is locally Noetherian. -/
theorem hasEtaleLocalProperty_baseSpace
    (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S] [IsLocallyNoetherian S] :
    HasEtaleLocalProperty B S hS (baseSpace B S hS).1
      (fun W : Scheme.{u} => IsLocallyNoetherian W) :=
  (isNoetherianSpace_baseSpace B S hS hZ).2.2

end FourierMukai.Examples

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Examples

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open ZeroObject in
/-- **Non-vacuity**: over an affine locally Noetherian base scheme `S`, the base space is locally
Noetherian, and `0` lies in `D^b_coh` and `D^+_coh` of every algebraic space. -/
theorem coherence_etaleLocal_nonVacuity (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] (X : AlgebraicSpaces B S hS) :
    HasEtaleLocalProperty B S hS (baseSpace B S hS).1
        (fun W : Scheme.{u} => IsLocallyNoetherian W) ∧
      DbCohH X (0 : D B S hS X) ∧ DplusCoh X (0 : D B S hS X) :=
  ⟨hasEtaleLocalProperty_baseSpace hZ,
    dbCohH_of_isZero (isZero_zero _),
    dplusCoh_of_isZero (isZero_zero _)⟩

end FourierMukai.Examples
