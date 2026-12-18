/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukaiSpaces
import FourierMukai.PreferredEquivalence.Basic
import FourierMukai.PreferredEquivalence.Qcqs
import FourierMukai.BaseChange.Discharge
import FourierMukai.Mates.Discharge
import FourierMukai.AlgebraicSpace.Conservative.NonVacuity
import FourierMukai.AlgebraicSpace.Supported.DetectingDischarge
import FourierMukai.AlgebraicSpace.DqcFunctors
import FourierMukai.WeakApproximability.AlgebraicSpace.ElementaryDistinguishedSquare
import FourierMukai.AlgebraicSpace.Supported.Discharge

/-!
# GL26 Appendix A over algebraic spaces, unconditional: Lemmas A.8, A.9

Guisado Villalgordo–Lank (GL26), Appendix A.  The results of `FourierMukai/PreferredEquivalence/`
use only tagged inputs that are already proved in `FourierMukaiFull` (`Discharge.lean`,
`LP26Inputs.lean`, `Supported.lean`, `Detecting.lean`); here they are stated with those inputs
filled in:

* **Lemma A.8** (`lem:etale_nbhd_preferred_class`):
  `pec_of_isElementaryDistinguishedSquare_unconditional`;
* **Lemma A.9** (`lem:preferred_eq_class`): `pec_of_qcqs_unconditional`.

Lemmas A.2, A.3 and A.7 are in `FourierMukai/AlgebraicSpace/Supported/PullbackPushforward.lean`.

The triangulated-subcategory instances `(QcohDerived B S hS X).IsTriangulated` and
`(CohomologySupportedOn … T).IsTriangulated`, which the `FourierMukaiSpaces` statements take as
instance arguments, are the local instances `isTriangulated_qcohDerived'`, `isTriangulated_support'`
(`FourierMukai/AlgebraicSpace/Supported/Discharge.lean`, Stacks 06UQ).  The statements are otherwise
those of `FourierMukai/PreferredEquivalence/`.

## Main results

* `pec_of_isElementaryDistinguishedSquare_unconditional`: Lemma A.8
  (`lem:etale_nbhd_preferred_class`).
* `pec_of_qcqs_unconditional`: Lemma A.9 (`lem:preferred_eq_class`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space RelativeWeakApprox

namespace RelativeFM.SpacesVerified

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance] HasDerivedCategory.standard Space.smallEtaleRingedSite_hasSheafify

attribute [local instance] pointTopology

attribute [local instance] isTriangulated_qcohDerived' isTriangulated_support'

open RelativeFM.Spaces RelativeFM.Spaces.Supported RelativeFM.Spaces.LP26
  RelativeFM.Spaces.AppendixA

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma A.8** (`lem:etale_nbhd_preferred_class`), unconditional: for an elementary
distinguished square of quasi-compact quasi-separated algebraic spaces, if `U` and `Y` satisfy
P.E.C. then so does `X` (`Spaces.AppendixA.pec_of_isElementaryDistinguishedSquare`, the proof of
GL26, with its inputs
proved). -/
theorem pec_of_isElementaryDistinguishedSquare_unconditional (hZ : B.Contains (⊤_ Scheme.{u})) {X :
    AlgebraicSpaces B S hS}
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Uo : Subfunctor X.1} {fV : V ⟶ X.1}
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 Uo fV)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hUqs : IsAbsolutelyQuasiSeparated B S hS hZ Uo.toFunctor)
    (hVqc : IsQuasiCompactSpace B S hS V) (hVqs : IsAbsolutelyQuasiSeparated B S hS hZ V)
    (hU : PEC (edsOpen B S hS hsq)) (hV : PEC (edsEtale B S hS hsq)) : PEC X :=
  pec_of_isElementaryDistinguishedSquare
    hZ hsq hXqc hXqs hUqc hUqs hVqc hVqs hU hV

/-- **Lemma A.9** (`lem:preferred_eq_class`), unconditional: any quasi-compact quasi-separated
algebraic space satisfies P.E.C. (`Spaces.AppendixA.pec_of_qcqs`, the proof of GL26 by the
induction principle Stacks 09IT, with its inputs proved). -/
theorem pec_of_qcqs_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) : PEC X :=
  pec_of_qcqs
    hZ X hXqc hXqs

end RelativeFM.SpacesVerified
