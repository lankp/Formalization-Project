/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Openness.RepresentativeIndependence
import FourierMukai.Openness.OpenLoci
import FourierMukai.Openness.FourierMukaiLocus
import FourierMukai.AlgebraicSpace.Points.DerivedNakayamaDischarge

/-!
# GL26 Lemma 12.2, Theorem 12.9 and Theorem 1.2 from Lemma 9.2

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §12 and
§1: the statements of `FourierMukai/Statements/Main.lean` for

* **Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`):
  `fFOrEquivOn_fibreTransform_iff_of_point_eq_of_relativeDualBaseChange`;
* **Theorem 12.9** (`thm:fm_locus_weak_approx`):
  `isOpen_FMLocus_and_preimage_FMLocus_eq_of_relativeDualBaseChange`;
* **Theorem 1.2** (`thm:fm_locus`):
  `isOpen_FMLocus_fmLocus_and_preimage_eq_of_relativeDualBaseChange`,

obtained by composing the results of `FourierMukai/Openness/` and `FourierMukai/Equivalence/`:

* Proposition 10.11 (1) from Lemma 9.2 and Corollary 9.4
  (`DescentAscent.descent_dbCoh_quasiAffine_faithfullyFlat_of_rightAdjoint_dbCoh`), hence Lemma 12.2
  (`fFOrEquivOn_fibreTransform_iff_of_point_eq_of_descent`)
  and Corollary 12.4 (`preimage_fmLocus_eq_and_preimage_FMLocus_eq_of_representativeIndependence`);
* Theorem 12.3 (`isOpen_FMLocus_and_isOpen_fmLocus`);
* Theorem 12.9 from Lemma 12.2 and Theorem 12.3
  (`isOpen_FMLocus_and_preimage_FMLocus_eq_of_relPerfCase`), Theorem 1.2 from
  Theorem 12.9, Theorem 12.3 and Corollary 12.4
  (`isOpen_FMLocus_fmLocus_and_preimage_eq_of_isOpen_of_preimage_eq`).

## Premises

**GL26 Lemma 9.2** (`h92`, `BaseChangeAdjoints.RelativeDualBaseChangeStatement`) is
`BaseChangeAdjoints.isIso_relativeDualBaseChange_of_pullbackCompactGenerator`, from Lemma A.7 and
Lemma 5.7.  The other premises are GL26
results proved in `FourierMukaiSpaces` or in `FourierMukaiFull`: Lemma 3.2
(`h32`), Proposition 3.12 (`h312`, `h312c`), Lemma 4.4 (`h44`), Lemma 6.1 (`h61`), Proposition 6.2
(`h62`), Lemma 6.7 (`h67`), Corollary 1.4 (`h14`) and Corollary 9.4 (`h94`).  The remaining
hypotheses are tagged AxiomMath inputs.

No statement is changed: the three theorems prove the `def …Statement` of
`FourierMukai/Statements/Main.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Openness

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Mates RelativeFM.Spaces.QuasiPerfectRest
  RelativeFM.Spaces.DescentAscent

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable
  (h0E55 : Duality.Tag0E55Input B S hS)
  (hassoc : PullTensorAssocInput B S hS)
  (hbraid : PullTensorBraidingInput B S hS) (hT : TensorHomDiagonalPerfectInput B S hS)
  (hIN : Tag08INInput B S hS) (hN : ProperNoetherianInput B S hS)
  (hF : FlatBaseChangeInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (h08IR : Mates.Tag08IRInput B S hS) (hTF : Mates.TorIndependentOfFlatInput B S hS)
  (hTS : Mates.TorIndependentSymmInput B S hS)
  (h08IKp : Properness.Tag08IKInput B S hS)
  (h08H4 : PerfectLocality.PseudoCoherentPullbackInput B S hS)
  (h62 : Properness.IsRelativelyPerfectIffIsQuasiPerfectStatement (B := B) (S := S) (hS := hS))
  (h44 : ∀ hZ, RelPerfect.QuasiAffinePushReflectsBoundedStatement B S hS hZ)
  (h92 : BaseChangeAdjoints.RelativeDualBaseChangeStatement h0E55)
  (h312 : Properness.PerfOfTensorPointBoundedStatement (B := B) (S := S) (hS := hS))
  (hle : TensorIsLEInput B S hS)
  (hpt : Properness.PerfectTensorPseudoCoherentInput B S hS)
  (h08GK : Properness.Tag08GKInput B S hS) (hps : Properness.ProperFiniteTypeSupportInput B S hS)
  (hft : Properness.CoherentFiniteTypeInput B S hS)
  (hO : QuasiPerfect.StructureSheafQcohInput B S hS)
  (hLE : Perfectness.AffinePushforwardLEInput B S hS) (hGE : Perfectness.PushforwardGEInput B S hS)
  (hGEt : Perfectness.PerfectTensorGEInput B S hS) (hLEt : Perfectness.PerfectTensorLEInput B S hS)
  (h94 : BaseChangeAdjoints.RightAdjointPreservesDbCohStatement B S hS)
  (h312c : PerfOfFibreBoundedSomeClosedStatement B S hS)
  (h67 : Locus.PerfectLocusIsOpenStatement B S hS)
  (h54 : ∀ hZ, BoxGeneration.BoxObjIsCompactGeneratorQcStatement (B := B) (S := S) (hS := hS) hZ)
  (h09JB : QuasiPerfect.Tag09JBInput B S hS)
  (h14 : RelativelyPerfectIffPreservesStatement B S hS)
  (h61 : ExistsIsGEIffHomShiftEqZeroStatement B S hS)
  (hpush : ProperPushforwardMinusCohInput B S hS)

include h0E55 hassoc hbraid hT hIN hN
  hF hA h08IR hTF hTS h08IKp h08H4 h62 h44 h92 h312
  hle hpt h08GK hps hft hO hLE hGE hGEt hLEt h94 in
/-- **Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`) from Lemma 9.2 (`h92`) and
Corollary 9.4 (`h94`): `fFOrEquivOn_fibreTransform_iff_of_point_eq_of_descent` with Proposition
10.11 (1) given by
`DescentAscent.descent_dbCoh_quasiAffine_faithfullyFlat_of_rightAdjoint_dbCoh`. -/
theorem fFOrEquivOn_fibreTransform_iff_of_point_eq_of_relativeDualBaseChange :
    FibreRepresentativeIndependenceStatement B S hS :=
  fFOrEquivOn_fibreTransform_iff_of_point_eq_of_descent
    (h0E55 := h0E55)
    (h312 := h312) (h08H4 := h08H4) (h08IKp := h08IKp)
    (hle := hle) (hpt := hpt) (hN := hN) (h08GK := h08GK) (hps := hps) (hft := hft)
    (hIN := hIN) (hO := hO) (hLE := hLE) (hGE := hGE) (hGEt := hGEt)
    (hLEt := hLEt) (hF := hF) (hA := hA) (h08IR := h08IR) (hTF := hTF) (hTS := hTS)
    (h44 := h44)
    (descent_dbCoh_quasiAffine_faithfullyFlat_of_rightAdjoint_dbCoh
        h0E55
      hassoc hbraid hT hIN hN hF hA h08IR hTF hTS
      h08IKp h08H4 h62 h44 h92 h312 hle hpt h08GK hps hft
      hO hLE hGE hGEt hLEt h94) h94

include h0E55 hassoc hbraid hT hIN hN
  hF hA h08IR hTF hTS h08IKp h08H4 h62 h44 h92 h312
  hle hpt h08GK hps hft hO hLE hGE hGEt hLEt h94 h312c
  h67 h54 h09JB h14 h61 hpush in
/-- **Theorem 12.9** (`thm:fm_locus_weak_approx`) from Lemma 9.2 (`h92`):
`isOpen_FMLocus_and_preimage_FMLocus_eq_of_relPerfCase` with
Lemma 12.2 (`fFOrEquivOn_fibreTransform_iff_of_point_eq_of_relativeDualBaseChange`) and Theorem 12.3
(`isOpen_FMLocus_and_isOpen_fmLocus`).  The other premises
are GL26 results proved in the repository (module docstring). -/
theorem isOpen_FMLocus_and_preimage_FMLocus_eq_of_relativeDualBaseChange :
    FMLocusIsOpenAndBaseChangeStatement B S hS :=
  isOpen_FMLocus_and_preimage_FMLocus_eq_of_relPerfCase (h312 := h312) (h312c := h312c) (h62 := h62)
      (h67 := h67)
    (h08IK := h08IKp) (h08GK := h08GK) (hps := hps) (hft := hft) (hpct := hpt)
    (h08IN := hIN) (hO := hO)
    (hLE := hLE) (hGE := hGE) (hGEt := hGEt) (hLEt := hLEt) (hF := hF)
    (h08H4 := h08H4) (hN := hN)
    (h54 := h54)
    (h09JB := h09JB)
    (h08IR := h08IR) (h44 := h44) (htor := hTF) (hsymm := hTS)
    (h14 := h14) (h61 := h61) (hpush := hpush)
    (hle := hle)
    (fFOrEquivOn_fibreTransform_iff_of_point_eq_of_relativeDualBaseChange
        h0E55 hassoc hbraid hT
      hIN hN hF hA h08IR hTF hTS h08IKp
      h08H4 h62 h44 h92 h312 hle hpt h08GK hps hft hO hLE hGE hGEt
      hLEt h94)
    (isOpen_FMLocus_and_isOpen_fmLocus h0E55 hassoc
        hbraid hT
      hIN hN hF hA h08IR hTF hTS h08IKp h08H4 h62 h44 h92 h312 hpt
      h08GK hps hft hO hLE hGE hGEt hLEt h94
      hle)

include h0E55 hassoc hbraid hT hIN hN
  hF hA h08IR hTF hTS h08IKp h08H4 h62 h44 h92 h312
  hle hpt h08GK hps hft hO hLE hGE hGEt hLEt h94 h312c
  h67 h54 h09JB h14 h61 hpush in
/-- **Theorem 1.2** (`thm:fm_locus`) from Lemma 9.2 (`h92`): for proper flat morphisms
`f_i : Y_i ⟶ S'` of Noetherian algebraic spaces and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`, `FM(K)` is open
in `|S'|` and commutes with arbitrary Noetherian base change; if `K` is relatively perfect over
each `Y_i`, the same holds for `fm(K)`.
`isOpen_FMLocus_fmLocus_and_preimage_eq_of_isOpen_of_preimage_eq` with Theorem 12.9
(`isOpen_FMLocus_and_preimage_FMLocus_eq_of_relativeDualBaseChange`), Theorem 12.3
(`isOpen_FMLocus_and_isOpen_fmLocus`) and Corollary 12.4
(`preimage_fmLocus_eq_and_preimage_FMLocus_eq_of_representativeIndependence`).  Lemma 9.2 is
`BaseChangeAdjoints.isIso_relativeDualBaseChange_of_pullbackCompactGenerator`, from Lemma A.7 and
Lemma 5.7 (module docstring). -/
theorem isOpen_FMLocus_fmLocus_and_preimage_eq_of_relativeDualBaseChange :
    FMLociIsOpenAndBaseChangeStatement B S hS :=
  isOpen_FMLocus_fmLocus_and_preimage_eq_of_isOpen_of_preimage_eq
    (isOpen_FMLocus_and_preimage_FMLocus_eq_of_relativeDualBaseChange
        h0E55 hassoc hbraid hT
      hIN hN hF hA h08IR hTF hTS h08IKp
      h08H4 h62 h44 h92 h312 hle hpt h08GK hps hft hO hLE hGE hGEt
      hLEt h94 h312c h67 h54 h09JB h14 h61 hpush)
    (isOpen_FMLocus_and_isOpen_fmLocus h0E55 hassoc
        hbraid hT
      hIN hN hF hA h08IR hTF hTS h08IKp h08H4 h62 h44 h92 h312 hpt
      h08GK hps hft hO hLE hGE hGEt hLEt h94
      hle)
    (preimage_fmLocus_eq_and_preimage_FMLocus_eq_of_representativeIndependence
      (fFOrEquivOn_fibreTransform_iff_of_point_eq_of_relativeDualBaseChange
          h0E55 hassoc hbraid hT
        hIN hN hF hA h08IR hTF hTS h08IKp
        h08H4 h62 h44 h92 h312 hle hpt h08GK hps hft hO hLE hGE
        hGEt hLEt h94))

end RelativeFM.Spaces.Openness
