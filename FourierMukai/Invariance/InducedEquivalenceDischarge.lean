/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Invariance.InducedEquivalence
import FourierMukai.Invariance.RelativelyPerfectFree
import FourierMukai.Invariance.FieldDual
import FourierMukai.BaseChange.Properness.CoherentTestObjectsDischarge
import FourierMukai.Openness.RelativelyPerfectFreeQcDischarge
import FourierMukai.RelativelyPerfect.Discharge
import FourierMukai.BaseChange.Properness.Discharge
import FourierMukai.BaseChange.BoundedCoherent.Discharge

/-!
# GL26 Remarks 2.6 and 2.7, unconditional

Guisado Villalgordo–Lank (GL26), §2.1: Remarks 2.6 and 2.7 with every input proved.

## Main results

* **Remark 2.6** (`rmk:equivalences_induced`), `isEquivalenceOn_tfae_unconditional`: for
  Noetherian algebraic spaces `Y₁`, `Y₂` and an exact coproduct-preserving functor
  `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)`, `Φ` is an equivalence iff it restricts to one on `D^-_coh`, iff on
  `D^b_coh`, iff on `Perf`;
* **Remark 2.7** (`rem:rel_perfect_is_free`), all four cases,
  `isRelPerfOver_of_isEquivalenceOn_unconditional`;
* `existsIsGEIffHomShiftEqZeroStatement_unconditional`: Lemma 6.1 for `Z = |X|`
  (`Dbcoh.ExistsIsGEIffHomShiftEqZeroStatement`), a premise of Remark 2.6.

## Implementation notes

`isEquivalenceOn_tfae_unconditional` is `Spaces.Equivalences.isEquivalenceOn_tfae` with its
premises proved: Lemma 6.1, `Dbcoh.exists_isGE_iff_forall_shift_hom_eq_zero`; Proposition 3.12,
`Section6.perfOfFibreBoundedSomeClosedStatement_holds`; the closed-point step of Theorem 1.3,
`closedPointResidue`; duality over a field, `fieldDual`.
`isRelPerfOver_of_isEquivalenceOn_unconditional` is
`Spaces.Equivalences.isRelPerfOver_of_isEquivalenceOn` with Remark 2.6, Corollary 1.4 and every
input proved.

Statements are those of `FourierMukai/Invariance/`.  Non-vacuity:
`Spaces.Equivalences.nonVacuity_isEquivalenceOn_tfae`
(the identity functor of `D_qc` of the base space).

## References

* GL26: Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  arXiv:2609.01298, §2.1 (Remarks 2.6, 2.7), Theorem 1.3, Corollary 1.4, Proposition 3.12,
  Lemma 6.1.

## Tags

equivalence of derived categories, Fourier–Mukai transform, relatively perfect, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Equivalences

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Lemma 6.1** for `Z = |X|` (`Dbcoh.ExistsIsGEIffHomShiftEqZeroStatement`), unconditional:
`Dbcoh.exists_isGE_iff_forall_shift_hom_eq_zero` with its inputs proved. -/
theorem existsIsGEIffHomShiftEqZeroStatement_unconditional :
    Dbcoh.ExistsIsGEIffHomShiftEqZeroStatement B S hS :=
  Dbcoh.exists_isGE_iff_forall_shift_hom_eq_zero

/-- **Remark 2.6** (`rmk:equivalences_induced`), unconditional: for Noetherian algebraic spaces
`Y₁`, `Y₂` and an exact functor `Φ : D_qc(Y₁) ⟶ D_qc(Y₂)` that preserves coproducts, `Φ` is an
equivalence iff it restricts to an equivalence on `D^-_coh`, iff on `D^b_coh`, iff on `Perf`. -/
@[paper GL26 "rmk:equivalences_induced"]
theorem isEquivalenceOn_tfae_unconditional : IsEquivalenceOnTFAEStatement (B := B) (S := S) (hS :=
    hS) :=
  Equivalences.isEquivalenceOn_tfae (h61 := existsIsGEIffHomShiftEqZeroStatement_unconditional B S
      hS)
    (h312c := Section6.perfOfFibreBoundedSomeClosedStatement_holds B S hS) (hR := closedPointResidue
        B S hS)
    (hF := fieldDual B S hS)
    (h08IK := properness08IK B S hS)
    (hO := structureSheafQcoh B S hS)

/-- **Remark 2.7** (`rem:rel_perfect_is_free`), unconditional: for `f_i : Y_i ⟶ S'` proper
morphisms of Noetherian algebraic spaces and `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, if `Φ_K` induces an
equivalence on `D_qc`, `D^-_coh`, `D^b_coh` or `Perf`, then `K` is relatively perfect over each
`Y_i`. -/
@[paper GL26 "rem:rel_perfect_is_free"]
theorem isRelPerfOver_of_isEquivalenceOn_unconditional : IsRelPerfOverOfIsEquivalenceOnStatement (B
    := B) (S := S) (hS :=
    hS) :=
  Equivalences.isRelPerfOver_of_isEquivalenceOn (h26 := isEquivalenceOn_tfae_unconditional B S hS)
    (h14 := Section6.isRelativelyPerfect_iff_transformOver_preserves_unconditional (B := B) (S := S)
        (hS := hS))
    (hN := properNoetherian B S hS)

/-- **Remark 10.10**, unconditional: the equivalence case of Lemma 10.9 follows from Remark 2.6,
without relative perfectness of the kernel.  For `f_i : Y_i ⟶ S'` proper morphisms of Noetherian
algebraic spaces and `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)` (Lemma 10.9 takes `f_i` moreover flat and
`K ∈ D^b_coh`), `Φ_K` induces an equivalence on `D_qc` iff on `D^-_coh` iff on `D^b_coh` iff on
`Perf`.  The other two sentences of the remark are commentary on the proof of Lemma 10.9.

Source statement: The equivalence case of \Cref{lem:equivalences_induced} follows from
\Cref{rmk:equivalences_induced}, even without relative perfection assumptions on $K$. Nonetheless,
\Cref{rmk:equivalences_induced} requires weak approximability. The following proof only uses
generation techniques (plus the relative perfection assumptions) and can be seen as an alternative
to the weak approximability argument. -/
@[paper GL26 "10.10"]
theorem isEquivalenceOn_transformOver_tfae (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hY₁ : IsNoetherianSpace hZ Y₁) (hY₂ : IsNoetherianSpace hZ Y₂) (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DminusCoh _ K) :
    List.TFAE [IsEquivalenceOn (Spaces.Dqc Y₁) (Spaces.Dqc Y₂) (transformOver f₁ f₂ K),
      IsEquivalenceOn (DminusCoh Y₁) (DminusCoh Y₂) (transformOver f₁ f₂ K),
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
      IsEquivalenceOn (Spaces.Perf Y₁) (Spaces.Perf Y₂) (transformOver f₁ f₂ K)] :=
  Equivalences.isEquivalenceOn_transformOver_tfae (isEquivalenceOn_tfae_unconditional B S hS)
    (properNoetherian B S hS) hZ f₁ f₂ hY₁ hY₂ hf₁ hf₂ hK

/-- **Remark 6.3** (`rem:pseudocoherent_kernel_inducing_equiv_is_bounded`), unconditional: let
`f_i : Y_i ⟶ S'` be proper morphisms of Noetherian algebraic spaces and
`K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`.  If `Φ_K : D_qc(Y₁) ⥤ D_qc(Y₂)` is an equivalence, then
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  As in the remark: `K` is relatively perfect over `Y₂` (Remark 2.7,
`isRelPerfOver_of_isEquivalenceOn_unconditional`), hence bounded (Remark 4.2 (1)); and an object
of `D^-_coh` of a Noetherian space is pseudo-coherent (Stacks 08IK).

Source statement: Let $f_i\colon Y_i\to S$ be proper morphisms of Noetherian algebraic spaces
for $i=1,2$. Let $K\in D_{\operatorname{coh}}^-(Y_1\times_SY_2)$. If the Fourier--Mukai transform
$\Phi_K\colon D_{\operatorname{qc}}(Y_1)\to D_{\operatorname{qc}}(Y_2)$ is an equivalence, then
$K\in D_{\operatorname{coh}}^b(Y_1\times_SY_2)$. -/
@[paper GL26 "rem:pseudocoherent_kernel_inducing_equiv_is_bounded"]
theorem dbCoh_of_isEquivalenceOn_transformOver (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hY₁ : IsNoetherianSpace hZ Y₁)
    (hY₂ : IsNoetherianSpace hZ Y₂) (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {K : D B S hS (pullback f₁ f₂)} (hK : DminusCoh _ K)
    (hΦ : IsEquivalenceOn (Spaces.Dqc Y₁) (Spaces.Dqc Y₂) (transformOver f₁ f₂ K)) :
    DbCoh _ K :=
  ⟨dbqc_of_isRelativelyPerfect_unconditional _
      (isRelPerfOver_of_isEquivalenceOn_unconditional B S hS hZ f₁ f₂ hS' hY₁ hY₂ hf₁ hf₂ K hK
        (Or.inl hΦ)).2,
    Properness.isPseudoCoherent_of_dminusCoh (properness08IK B S hS) hZ
      (Dbcoh.isNoetherianSpace_of_isProperHom (properNoetherian B S hS) hZ (pullback.snd f₁ f₂)
        hY₂ (Dbcoh.isProperHom_snd hf₁)) hK⟩

end RelativeFM.SpacesVerified
