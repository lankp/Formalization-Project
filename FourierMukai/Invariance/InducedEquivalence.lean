/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Invariance.Compact
import FourierMukai.Invariance.PseudoCoherent
import FourierMukai.Invariance.Perfect

/-!
# GL26 Remark 2.6 over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.1,
**Remark 2.6** (`rmk:equivalences_induced`): for Noetherian algebraic spaces `Y₁`, `Y₂` and an
exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` that preserves coproducts, the following are equivalent:
(1) `Φ` is an equivalence; (2), (3), (4) `Φ` restricts to an equivalence on `D^-_coh`, on
`D^b_coh`, on `Perf`.

## What is proved

`isEquivalenceOn_tfae : Statements.IsEquivalenceOnTFAEStatement`, from the four implications of
`FourierMukai/Invariance/`:

| implication | theorem | file |
|---|---|---|
| (1) ⇒ (2) | `isEquivalenceOn_dminusCoh_of_isEquivalence` | `PseudoCoherent.lean` |
| (2) ⇒ (3) | `isEquivalenceOn_dbCoh_of_dminusCoh` | `BoundedBelow.lean` |
| (3) ⇒ (4) | `isEquivalenceOn_perf_of_dbCoh` | `Perfect.lean` |
| (4) ⇒ (1) | `isEquivalence_of_isEquivalenceOn_perf` | `Compact.lean` |

## Proof

As in GL26, (1) ⇒ (2) ⇒ (3) ⇒ (4) are proved directly, without Canonaco–Haesemeyer–Neeman–Stellari,
Theorem B: each of `D^-_coh`, `D^b_coh`, `Perf` has a description inside `D_qc`, `D^-_coh`,
`D^b_coh` preserved by any equivalence (LP26 Lemma 5.9 with Lemma A.9, `lem:preferred_eq_class`;
Lemma 6.1, `lem:boundedness_via_coaisle`; Stacks 09M8 and 09MB with Proposition 3.12,
`prop:perfectness`).  (4) ⇒ (1) is GL26's argument (Neeman 1996, Theorem 5.1, and Lemma 2.5,
`lem:equivalence_or_fully_faithful_via_compacts`).

## Deviations

Deviation (stronger): The implications (1) ⇒ (2) ⇒ (3) ⇒ (4) hold for every exact `Φ`, not
necessarily preserving coproducts (`isEquivalenceOn_dminusCoh_of_isEquivalence`,
`isEquivalenceOn_dbCoh_of_dminusCoh`, `isEquivalenceOn_perf_of_dbCoh`); coproducts are used only
for (4) ⇒ (1).

## Assumptions

Premise: `Equivalences.FieldDualStatement` (duality over a field, to be discharged in
`FourierMukaiFull`; `Perfect.lean`).  GL26 Lemma 6.1
(`Dbcoh.exists_isGE_iff_forall_shift_hom_eq_zero`), the closed-point step of GL26 Theorem 1.3
(`Properness.exists_representative_isPseudoCoherent_push_unitD`) and GL26 Proposition 3.12,
closed-point variant (`SpacesVerified.Lemma39.perf_of_fibreBoundedSomeClosed`), are used
directly.  The remaining hypotheses are tagged AxiomMath inputs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Equivalences

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.DescentAscent
  RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Supported

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Remark 2.6** (`rmk:equivalences_induced`), over algebraic spaces: for Noetherian algebraic
spaces `Y₁`, `Y₂` and an exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` that preserves coproducts, `Φ` is
an equivalence iff it restricts to an equivalence on `D^-_coh`, iff on `D^b_coh`, iff on `Perf`.
The premise `hF` is duality over a field (`FieldDualStatement`); GL26 Lemma 6.1
(`Dbcoh.exists_isGE_iff_forall_shift_hom_eq_zero`), the closed-point step of GL26 Theorem 1.3
(`Properness.exists_representative_isPseudoCoherent_push_unitD`) and GL26 Proposition 3.12
((7) ⇒ (1), `SpacesVerified.Lemma39.perf_of_fibreBoundedSomeClosed`) are used directly. -/
theorem isEquivalenceOn_tfae
    (hF : FieldDualStatement B S hS)
    : IsEquivalenceOnTFAEStatement (B := B) (S := S) (hS := hS)
        := by
  intro hZ Y₁ Y₂ hY₁ hY₂ _ _ Φ _ _ hΦ
  tfae_have 1 → 2 := fun _ =>
    isEquivalenceOn_dminusCoh_of_isEquivalence
      hZ Φ hY₁ hY₂
  tfae_have 2 → 3 :=
    isEquivalenceOn_dbCoh_of_dminusCoh
      hZ Φ hY₁ hY₂
  tfae_have 3 → 4 :=
    isEquivalenceOn_perf_of_dbCoh hF
      hZ Φ hY₁ hY₂
  tfae_have 4 → 1 :=
    isEquivalence_of_isEquivalenceOn_perf Φ hY₁.1
      hY₁.2.1 hY₂.1 hY₂.2.1 hΦ
  tfae_finish

end RelativeFM.Spaces.Equivalences
