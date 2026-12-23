/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Openness.RelativelyPerfectFreeQc
import FourierMukai.Invariance.BoundedBelow
import FourierMukai.BaseChange.Adjoints.Transform

/-!
# GL26 Remark 2.7 over algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.1,
**Remark 2.7** (`rem:rel_perfect_is_free`): let `f_i : Y_i ⟶ S'` be proper morphisms of Noetherian
algebraic spaces and `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`.  If `Φ_K` induces an equivalence on any of
`D_qc`, `D^-_coh`, `D^b_coh` or `Perf`, then `K` is relatively perfect over each `Y_i`.

## What is proved

`isRelPerfOver_of_isEquivalenceOn : Statements.IsEquivalenceOnTFAEStatement →
Statements.IsRelPerfOverOfIsEquivalenceOnStatement`, GL26's argument: `Φ_K : D_qc(Y₁) ⟶ D_qc(Y₂)` is
exact and preserves coproducts (it is a left adjoint, `BaseChangeAdjoints.transformAdj`), so by
Remark 2.6 (`h26`) an equivalence on any of `D_qc`, `D^-_coh`, `D^b_coh` or `Perf` is an equivalence
on all four; in particular `Φ_K(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)` and `Φ_K(Perf(Y₁)) ⊆ Perf(Y₂)`, and
Corollary 1.4 (`Dbcoh.isRelativelyPerfect_iff_transformOver_preserves`) gives that `K` is
relatively perfect over each `Y_i`.

## Rendering

`Φ_K` on `D(𝒪)` is `Statements.transformOver f₁ f₂ K`; its restriction to `D_qc` is
`BaseChangeAdjoints.transform` (`DescentAscent.transformDqcIso`), and "induces an equivalence on
`𝒮`" for the two is the same statement (`DescentAscent.isEquivalenceOn_iff_of_iso`).

## Assumptions

Premise: `h26` (GL26 Remark 2.6, `Equivalences.isEquivalenceOn_tfae`).  GL26 Corollary 1.4
(`Dbcoh.isRelativelyPerfect_iff_transformOver_preserves`) is used by name.  The remaining
hypotheses are the tagged AxiomMath inputs of `BaseChangeAdjoints.transformAdj`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.Equivalences

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.BaseChange
  RelativeFM.Spaces.BaseChangeAdjoints RelativeFM.Spaces.Dbcoh RelativeFM.Spaces.DescentAscent
  RelativeFM.Spaces.Perfectness RelativeFM.Spaces.BoxGeneration RelativeFM.Spaces.Supported
  RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.Openness RelativeWeakApprox

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

set_option maxHeartbeats 400000 in
-- `Φ_K = Rp₂_* ∘ (- ⊗ K) ∘ Lp₁^*` on `D_qc`, its shift structure and its right adjoint are large
set_option synthInstance.maxHeartbeats 400000 in
-- the shift structure of `Φ_K` (as in `tfae_fFOrEquivOn_dqc_dbCoh_perf_core`)
/-- From Remark 2.6 (`h26`): for `f_i : Y_i ⟶ S'` proper morphisms of Noetherian algebraic spaces
and `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, `Φ_K` induces an equivalence on `D_qc` iff on `D^-_coh` iff on
`D^b_coh` iff on `Perf`, with no relative perfectness of `K`.  `Φ_K` is an exact left adjoint on
`D_qc` (`transformAdj`), so Remark 2.6 applies to it. -/
theorem isEquivalenceOn_transformOver_tfae
    (h26 : IsEquivalenceOnTFAEStatement (B := B) (S := S) (hS := hS))
    (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hY₁ : IsNoetherianSpace hZ Y₁) (hY₂ : IsNoetherianSpace hZ Y₂) (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DminusCoh _ K) :
    List.TFAE [IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
      IsEquivalenceOn (DminusCoh Y₁) (DminusCoh Y₂) (transformOver f₁ f₂ K),
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
      IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] := by
  have hW := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have := Dqc_isTriangulated Y₁
  have := Dqc_isTriangulated Y₂
  have := Dqc_isTriangulated (pullback f₁ f₂)
  have : (Dqc Y₂).IsClosedUnderIsomorphisms := Supported.isClosedUnderIsomorphisms_qcohDerived Y₂
  have : (DminusCoh Y₂).IsClosedUnderIsomorphisms := ⟨fun e h => dminusCoh_of_iso e h⟩
  have hKq : Dqc _ K := Properness.dqc_of_dminusCoh hK
  have hp₁ := isQcqsHom_fst hZ f₁ f₂ hY₁ hW hf₂
  have hp₂ := isQcqsHom_snd hZ f₁ f₂ hY₂ hW hf₁
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  -- `Φ_K` on `D_qc`: exact, and a left adjoint
  let F := pullQc (pullback.fst f₁ f₂) ⋙ tensorQcRight Kq ⋙
    pushQc (pullback.snd f₁ f₂) hp₂.qc hp₂.qs
  let adj : F ⊣ _ := transformAdj (pullback.fst f₁ f₂)
    (pullback.snd f₁ f₂) hp₁.qc hp₁.qs hp₂ (coheratorAdj hZ _ hW.1 hW.2.1) Kq
  have hcop : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) F := fun I =>
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  let e := transformDqcIso f₁ f₂ hp₂.qc hp₂.qs Kq
  have h26' := h26 hZ hY₁ hY₂ F hcop
  have e₁ : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) ↔ F.IsEquivalence :=
    (isEquivalenceOn_iff_of_iso e le_rfl le_rfl).trans
      (isEquivalenceOn_iff_of_forall (fun X => X.property) (fun Y => Y.property))
  have e₂ := (isEquivalenceOn_iff_of_iso e (fun _ h => Properness.dqc_of_dminusCoh h)
    (fun _ h => Properness.dqc_of_dminusCoh h)).trans (h26'.out 1 2).symm
  have e₃ := (isEquivalenceOn_iff_of_iso e dbCoh_le_dqc dbCoh_le_dqc).trans (h26'.out 1 3).symm
  have e₄ := (isEquivalenceOn_iff_of_iso e Perfectness.perf_le_dqc Perfectness.perf_le_dqc).trans
    (h26'.out 1 4).symm
  tfae_have 1 ↔ 2 := e₁.trans e₂.symm
  tfae_have 1 ↔ 3 := e₁.trans e₃.symm
  tfae_have 1 ↔ 4 := e₁.trans e₄.symm
  tfae_finish

/-- **Remark 2.7** (`rem:rel_perfect_is_free`), from Remark 2.6 (`h26`) and Corollary 1.4
(`Dbcoh.isRelativelyPerfect_iff_transformOver_preserves`): for `f_i : Y_i ⟶ S'` proper morphisms
of Noetherian algebraic spaces and `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, if `Φ_K` induces an equivalence on
`D_qc`, `D^-_coh`, `D^b_coh` or `Perf`, then `K` is relatively perfect over each `Y_i`.  GL26's
argument: `Φ_K` is an exact left
adjoint on `D_qc`, so by Remark 2.6 it induces an equivalence on `D^b_coh` and on `Perf`
(`isEquivalenceOn_transformOver_tfae`), and Corollary 1.4 applies. -/
theorem isRelPerfOver_of_isEquivalenceOn (h26 : IsEquivalenceOnTFAEStatement (B := B) (S := S) (hS
    := hS))
    :
    IsRelPerfOverOfIsEquivalenceOnStatement (B := B) (S := S) (hS := hS) := by
  intro hZ S' Y₁ Y₂ f₁ f₂ hS' hY₁ hY₂ hf₁ hf₂ K hK h
  have ht := isEquivalenceOn_transformOver_tfae h26 hZ f₁ f₂ hY₁ hY₂ hf₁ hf₂ hK
  have hq : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) := by
    rcases h with h | h | h | h
    · exact h
    · exact (ht.out 1 2).2 h
    · exact (ht.out 1 3).2 h
    · exact (ht.out 1 4).2 h
  have hb : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) := (ht.out 1 3).1 hq
  have hp : IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K) := (ht.out 1 4).1 hq
  obtain ⟨h14a, h14b⟩ := Spaces.Dbcoh.isRelativelyPerfect_iff_transformOver_preserves hZ f₁ f₂ hS'
      hf₁ hf₂ K hK
  exact ⟨h14a.2 hb.1, h14b.2 hp.1⟩

end RelativeFM.Spaces.Equivalences
