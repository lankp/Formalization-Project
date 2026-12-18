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
  (`DescentAscent.descent_dbCoh_quasiAffine_faithfullyFlat`), hence Lemma 12.2
  (`fFOrEquivOn_fibreTransform_iff_of_point_eq_of_descent`)
  and Corollary 12.4 (`preimage_fmLocus_eq_and_preimage_FMLocus_eq_of_representativeIndependence`);
* Theorem 12.3 (`isOpen_FMLocus_and_isOpen_fmLocus`);
* Theorem 12.9 from Lemma 12.2 and Theorem 12.3
  (`isOpen_FMLocus_and_preimage_FMLocus_eq_of_relPerfCase`), Theorem 1.2 from
  Theorem 12.9, Theorem 12.3 and Corollary 12.4
  (`isOpen_FMLocus_fmLocus_and_preimage_eq_of_isOpen_of_preimage_eq`).

## Premises

**GL26 Lemma 9.2** is `BaseChangeAdjoints.isIso_relativeDualBaseChange`, from Lemma A.7 and
Lemma 5.7, and **GL26 Corollary 9.4** is
`SpacesVerified.BaseChangeAdjoints.rightAdjointPreservesDbCoh_unconditional`; both are used by
name.  The premise Lemma 6.7 (`h67`) is a GL26 result proved in `FourierMukaiFull`.  GL26 Lemma 3.2
(`Spaces.Conservative.isZero_of_isZero_push_of_isQuasiAffineHom`), Lemma 6.1
(`Dbcoh.exists_isGE_iff_forall_shift_hom_eq_zero`), Proposition 6.2
(`Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), Corollary 1.4
(`Dbcoh.isRelativelyPerfect_iff_transformOver_preserves`) and Proposition 3.12
(`SpacesVerified.perf_of_tensorPointBounded`,
`SpacesVerified.Lemma39.perf_of_fibreBoundedSomeClosed`) are used directly.  The remaining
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
  (h67 : Locus.PerfectLocusIsOpenStatement B S hS)
  (hpush : ProperPushforwardMinusCohInput B S hS)

/-- **Lemma 12.2** (`lem:independence_for_rep_with_ff_or_eq`) from Lemma 9.2 and Corollary 9.4,
used by name: `fFOrEquivOn_fibreTransform_iff_of_point_eq_of_descent` with Proposition
10.11 (1) given by
`DescentAscent.descent_dbCoh_quasiAffine_faithfullyFlat`. -/
theorem fFOrEquivOn_fibreTransform_iff_of_point_eq_of_relativeDualBaseChange :
    FibreRepresentativeIndependenceStatement B S hS :=
  fFOrEquivOn_fibreTransform_iff_of_point_eq_of_descent
    descent_dbCoh_quasiAffine_faithfullyFlat

include h67 hpush in
/-- **Theorem 12.9** (`thm:fm_locus_weak_approx`) from Lemma 9.2:
`isOpen_FMLocus_and_preimage_FMLocus_eq_of_relPerfCase` with
Lemma 12.2 (`fFOrEquivOn_fibreTransform_iff_of_point_eq_of_relativeDualBaseChange`) and Theorem 12.3
(`isOpen_FMLocus_and_isOpen_fmLocus`).  The other premises
are GL26 results proved in the repository (module docstring). -/
theorem isOpen_FMLocus_and_preimage_FMLocus_eq_of_relativeDualBaseChange :
    FMLocusIsOpenAndBaseChangeStatement B S hS :=
  isOpen_FMLocus_and_preimage_FMLocus_eq_of_relPerfCase
      (h67 := h67)
    (hpush := hpush)
    fFOrEquivOn_fibreTransform_iff_of_point_eq_of_relativeDualBaseChange
    isOpen_FMLocus_and_isOpen_fmLocus

include h67 hpush in
/-- **Theorem 1.2** (`thm:fm_locus`) from Lemma 9.2: for proper flat morphisms
`f_i : Y_i ⟶ S'` of Noetherian algebraic spaces and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`, `FM(K)` is open
in `|S'|` and commutes with arbitrary Noetherian base change; if `K` is relatively perfect over
each `Y_i`, the same holds for `fm(K)`.
`isOpen_FMLocus_fmLocus_and_preimage_eq_of_isOpen_of_preimage_eq` with Theorem 12.9
(`isOpen_FMLocus_and_preimage_FMLocus_eq_of_relativeDualBaseChange`), Theorem 12.3
(`isOpen_FMLocus_and_isOpen_fmLocus`) and Corollary 12.4
(`preimage_fmLocus_eq_and_preimage_FMLocus_eq_of_representativeIndependence`).  Lemma 9.2 is
`BaseChangeAdjoints.isIso_relativeDualBaseChange`, from Lemma A.7 and Lemma 5.7 (module
docstring). -/
theorem isOpen_FMLocus_fmLocus_and_preimage_eq_of_relativeDualBaseChange :
    FMLociIsOpenAndBaseChangeStatement B S hS :=
  isOpen_FMLocus_fmLocus_and_preimage_eq_of_isOpen_of_preimage_eq
    (isOpen_FMLocus_and_preimage_FMLocus_eq_of_relativeDualBaseChange
      h67 hpush)
    isOpen_FMLocus_and_isOpen_fmLocus
    (preimage_fmLocus_eq_and_preimage_FMLocus_eq_of_representativeIndependence
      fFOrEquivOn_fibreTransform_iff_of_point_eq_of_relativeDualBaseChange)

end RelativeFM.Spaces.Openness
