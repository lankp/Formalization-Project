/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Openness.Locus.RelativelyPerfect
import FourierMukai.Reflexivity.EtaleLocal
import FourierMukai.Reflexivity.Basic
import FourierMukai.BaseChange.BoundedCoherent.BaseChangeCoherentDischarge
import FourierMukai.Perfectness.Locus.IsOpen
import FourierMukaiSpaces
import FourierMukai.BaseChange.Discharge
import FourierMukai.AlgebraicSpace.Conservative.Discharge
import FourierMukai.AlgebraicSpace.DqcFunctors
import FourierMukai.AlgebraicSpace.InternalHom.Discharge
import FourierMukai.BaseChange.Properness.Inputs
import FourierMukai.WeakApproximability.AlgebraicSpace.ElementaryDistinguishedSquare
import FourierMukai.RelativelyQuasiPerfect.Discharge
import FourierMukai.AlgebraicSpace.Supported.Discharge
import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.CompactGenerator
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackSheafHomMapEtaleIso

/-!
# GL26 Proposition 12.8, unconditional (item 17 (a))

Guisado Villalgordo–Lank (GL26): the inputs of `Spaces/Locus` are proved, and with them
**Proposition 12.8** (`prop:relatively_perfect_locus`) holds unconditionally.

## Main results

* `perfectLocusIsOpenStatement_unconditional : Locus.PerfectLocusIsOpenStatement` (GL26
  Lemma 6.7), proved: `isOpen_setOf_exists_represents_perf_pull`
  (`FourierMukai/Perfectness/Locus/IsOpen.lean`);
* **Proposition 12.8** (`prop:relatively_perfect_locus`): `isOpen_relPerfLocusFst` (over `Y₁`,
  `f₂` flat) and `isOpen_relPerfLocusSnd` (over `Y₂`, `f₁` flat).

## Implementation notes

Statements copied verbatim from `FourierMukai/Reflexivity/EtaleLocal.lean`,
`FourierMukai/Openness/Locus/RelativelyPerfect.lean` (inputs passed by name).  Non-vacuity: those of
the `FourierMukaiSpaces` files (`FourierMukai/Reflexivity/NonVacuity.lean`, `Spaces/Locus`), whose
hypotheses on spaces are met by `setup_hypotheses_satisfiable_unconditional`.

## References

* GL26 Lemmas 3.2, 6.7, Proposition 12.8.

## Tags

derived reflexivity, relatively perfect locus, openness, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.SpacesVerified.Section6

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.RelPerfect
  RelativeFM.Spaces.Perfectness RelativeFM.Spaces.Properness RelativeFM.Spaces.Dbcoh
  RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.Supported RelativeFM.Spaces.Reflexive
  RelativeFM.Spaces.Locus

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

section Inputs

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Lemma 6.7** (`lem:perfect_locus_open`) as the statement-input of `Spaces/Locus`, proved
(`isOpen_setOf_exists_represents_perf_pull`). -/
theorem perfectLocusIsOpenStatement_unconditional : Locus.PerfectLocusIsOpenStatement B S hS :=
  fun hZ _ hN _ hE => Lemma67.isOpen_setOf_exists_represents_perf_pull hZ hN hE

end Inputs

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Proposition 12.8** (`prop:relatively_perfect_locus`), over `Y₁`, unconditional: let `S'` be
a Noetherian algebraic space, `f₁ : Y₁ ⟶ S'` proper, `f₂ : Y₂ ⟶ S'` proper and flat and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The set of `p ∈ |S'|` such that `L(t')^*K` is relatively perfect over
`Y₁ ×_{S'} Spec k`, for a representative `t : Spec k ⟶ S'` of `p`, is open
(`Locus.isOpen_relPerfLocusFst` with its inputs proved). -/
@[paper GL26 "prop:relatively_perfect_locus" "(over Y₁)"]
theorem isOpen_relPerfLocusFst (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) :
    IsOpen (relPerfLocusFst f₁ f₂ K) :=
  Locus.isOpen_relPerfLocusFst (h312c := Section6.perfOfFibreBoundedSomeClosedStatement_holds B S
      hS)
    (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h67 :=
        perfectLocusIsOpenStatement_unconditional B S hS)
    (h08IK := properness08IK B S
        hS)
    (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
    (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
    (hF := flatBaseChange B S hS)
    (hN := properNoetherian B S hS)
    (hZ := hZ) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁) (hf₂ := hf₂) (hfl₂ := hfl₂)
    (hK := hK)

/-- **Proposition 12.8** (`prop:relatively_perfect_locus`), over `Y₂`, unconditional: let `S'` be
a Noetherian algebraic space, `f₁ : Y₁ ⟶ S'` proper and flat, `f₂ : Y₂ ⟶ S'` proper and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  The set of `p ∈ |S'|` such that `L(t')^*K` is relatively perfect over
`Y₂ ×_{S'} Spec k`, for a representative `t : Spec k ⟶ S'` of `p`, is open
(`Locus.isOpen_relPerfLocusSnd` with its inputs proved). -/
@[paper GL26 "prop:relatively_perfect_locus" "(over Y₂)"]
theorem isOpen_relPerfLocusSnd (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) :
    IsOpen (relPerfLocusSnd f₁ f₂ K) :=
  Locus.isOpen_relPerfLocusSnd (h312c := Section6.perfOfFibreBoundedSomeClosedStatement_holds B S
      hS)
    (h62 := isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh_unconditional B S hS) (h67 :=
        perfectLocusIsOpenStatement_unconditional B S hS)
    (h08IK := properness08IK B S
        hS)
    (h08GK := properness08GK B S hS) (hps := properFiniteTypeSupport B S hS)
    (hft := coherentFiniteType B S hS) (hpct := perfectTensorPseudoCoherent B S hS)
    (hF := flatBaseChange B S hS)
    (hN := properNoetherian B S hS)
    (hZ := hZ) (f₁ := f₁) (f₂ := f₂) (hS' := hS') (hf₁ := hf₁) (hfl₁ := hfl₁) (hf₂ := hf₂)
    (hK := hK)

end RelativeFM.SpacesVerified.Section6
