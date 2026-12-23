/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.BaseChange.Adjoints.Transform
import FourierMukai.RelativelyQuasiPerfect.UpperShriekPullback
import FourierMukai.RelativelyQuasiPerfect.DualRelativelyPerfect
import FourierMukai.RelativelyQuasiPerfect.Adjoint
import FourierMukai.BaseChange.Properness.PerfectnessCoincide
import FourierMukai.BaseChange.BoundedCoherent.Coherent
import FourierMukai.BaseChange.BoundedCoherent.Triangulated
import FourierMukai.IntegralTransform.Kernels.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
import FourierMukai.BaseChange.Properness.Converse
import FourierMukai.Reflexivity.Involution
import FourierMukai.Duality.NonVacuity
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FinitePresentation

/-!
# GL26 Corollary 9.4: the right adjoint of `Φ_K` restricts to `D^b_coh`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9
(`sec:base_change_for_adjoints`).

**Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`): let
`f_i : Y_i ⟶ S` be proper flat morphisms of Noetherian algebraic spaces and
`K ∈ D_qc(Y₁ ×_S Y₂)` pseudocoherent and relatively perfect over each `Y_i`.  The right adjoint
`Φ_{K^r} : D_qc(Y₂) ⥤ D_qc(Y₁)` of `Φ_K` (Proposition 9.3 (1)) restricts to `D^b_coh`; therefore
`Φ_K ⊣ Φ_{K^r}` on `D^b_coh`.

## What is proved

* `dbCoh_qcHom_upperTimes_structure`: **the relative dual of a relatively perfect pseudo-coherent
  object is in `D^b_coh`**: for `p : W ⟶ X` proper between Noetherian algebraic spaces and
  `E ∈ D_qc(W)` pseudo-coherent and `p`-perfect, `𝐑𝓗om(E, p^×𝒪_X) ∈ D^b_coh(W)`.  At
  `p = f'₁ : Y₁ ×_{S'} Y₂ ⟶ Y₂` this is the "in particular" clause of **Proposition 9.3**
  (`prop:right_adjoint_pullback`): the kernel `K^r = 𝐑𝓗om(K, (f'₁)^!𝒪_{Y₂})` of the right adjoint
  of `Φ_K` is bounded and pseudo-coherent.
* **`dbCoh_obj_of_adjunction_transformOver`: Corollary 9.4**, for every right adjoint `R` of every
  functor `F : D_qc(Y₁) ⥤ D_qc(Y₂)` representing `Φ_K` on `D_qc` (`F ⋙ ι ≅ ι ⋙ Φ_K`).  Right
  adjoints are unique up to isomorphism and `D^b_coh` is closed under isomorphisms, so this is
  GL26's statement about the right adjoint `Φ_{K^r}` of Proposition 9.3 (1); the form for
  `Φ_{K^r}` and the adjunction on `D^b_coh` are
  `Spaces.BaseChangeAdjoints.dbCoh_obj_of_rightAdjointKernel` and
  `Spaces.BaseChangeAdjoints.exists_adjunction_dbCoh_rightAdjointKernel`.
* Helpers used here and by Lemma 10.9: `D^b_coh` is closed under isomorphisms and lies in `D_qc`;
  the projections of `Y₁ ×_S Y₂` are quasi-compact quasi-separated morphisms of qcqs spaces.

## Proofs (GL26's)

* `𝐑𝓗om(E, p^×𝒪) ∈ D^b_coh` ("follows from Lemmas 5.15 and 5.3"): `p` is separated of finite
  presentation (Stacks 06G4, AxiomMath's `isFinitePresentation_of_isFiniteType`); with the trivial
  compactification `p = p ∘ 𝟙`, Lemma 2.22 gives `p^×𝒪 ≅ p^!𝒪`, which lies in `D^+_coh` by Lemma
  5.15 (`SpacesVerified.Duality.dplusCoh_upperShriek_obj`).  `E` is `p`-quasi-perfect (Proposition
  6.2 and Stacks 08IK), so Lemma 5.3 (2) and (3) give `R𝓗om(E, p^×𝒪) ∈ D^b_coh`, and Lemma 2.11
  carries this to `𝐑𝓗om(E, p^×𝒪)`.
* Corollary 9.4:
  1. `K` is `f'₁`-quasi-perfect (Proposition 6.2, "⇒"), so Proposition 5.12 at `G = 𝒪` identifies
     the right adjoint of `Φ_K` with `A ↦ R(f'₂)_*(K^r ⊗^L L(f'₁)^*A)` (`transformAdjOfIso`;
     Lemma 9.2 is not needed at `t = 1`);
  2. `K^r` is `f'₁`-quasi-perfect by Lemma 5.10 (Ballard, with `𝒪 ∈ Perf`,
     `QuasiPerfectRest.perf_structureObj`; `K^r` is the sheaf `R𝓗om` of Lemma 5.10 through the
     counit of the coherator, Lemma 2.11), hence `f'₁`-perfect by Proposition 6.2, `K^r` being
     pseudo-coherent, so in `D^-_coh` (Stacks 08IK);
  3. so `K^r ⊗^L L(f'₁)^*A ∈ D^b_coh(Y₁ ×_S Y₂)` for `A ∈ D^b_coh(Y₂)` (relative perfectness and
     Stacks 09J9), and `R(f'₂)_*` preserves `D^b_coh` (`f'₂` proper, Stacks 08GK): the
     proof of Proposition 6.8, (1) ⇒ (2), for the transform from `Y₂` to `Y₁`.

## Rendering

`f^!` is written `f^×` (`f'₁` is proper; Lemma 2.22).  `𝐑𝓗om(K, -)` is `qcHom adjZ K` for a
coherator `adjZ` of `Y₁ ×_S Y₂` (Lemma 2.11).

## Inputs

The helpers use none.  `dbCoh_qcHom_upperTimes_structure`: those of Lemmas 2.22, 5.3 (2)
(with Stacks 0GFI), Proposition 6.2, Stacks 08IK,
`AlgebraicGeometry.Space.isNoetherian_of_isProper`, `Stacks.SheafOfModules.isCoherentOnSite_of_iso`
and `Stacks.SheafOfModules.isCoherentOnSite_zero`.  `dbCoh_obj_of_adjunction_transformOver`:
moreover those of Proposition 5.12
(`QuasiPerfectRest.isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect`), Lemma 5.10 and of the
proof of Proposition 6.8 (Stacks 08IK, 08GK, 09J9 and the support inputs).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Duality
  RelativeFM.Spaces.QuasiPerfect RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.Dbcoh
  RelativeFM.Spaces.Properness RelativeFM.Spaces.Kernels RelativeFM.Spaces.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Helpers -/

section Helpers

variable {hZ : B.Contains (⊤_ Scheme.{u})} {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'}
  {f₂ : Y₂ ⟶ S'}

variable (hZ f₁ f₂) in
/-- The projections of `Y₁ ×_{S'} Y₂` are quasi-compact and quasi-separated morphisms of
quasi-compact quasi-separated spaces when `f₁`, `f₂` are proper and the spaces Noetherian. -/
theorem isQcqsHom_fst (hY₁ : IsNoetherianSpace hZ Y₁) (hW : IsNoetherianSpace hZ (pullback f₁ f₂))
    (hf₂ : IsProperHom f₂) : IsQcqsHom hZ (pullback.fst f₁ f₂) :=
  ⟨hW.1, hW.2.1, hY₁.2.1, isQuasiCompact_of_isProper (isProperHom_fst hf₂),
    isQuasiSeparated_of_isProper (isProperHom_fst hf₂)⟩

variable (hZ f₁ f₂) in
/-- The second projection, as `isQcqsHom_fst`. -/
theorem isQcqsHom_snd (hY₂ : IsNoetherianSpace hZ Y₂) (hW : IsNoetherianSpace hZ (pullback f₁ f₂))
    (hf₁ : IsProperHom f₁) : IsQcqsHom hZ (pullback.snd f₁ f₂) :=
  ⟨hW.1, hW.2.1, hY₂.2.1, isQuasiCompact_of_isProper (isProperHom_snd hf₁),
    isQuasiSeparated_of_isProper (isProperHom_snd hf₁)⟩

end Helpers

/-! ### The kernel of the right adjoint -/

/-- A proper morphism of algebraic spaces with Noetherian target and source is a 1-morphism of
`(Sp/S)_{Noeth,sep,fp}`: proper morphisms are separated and of finite type, and a quasi-separated
morphism of finite type into a locally Noetherian space is of finite presentation (Stacks 06G4,
AxiomMath's `isFinitePresentation_of_isFiniteType`). -/
theorem isNoethSepFpHom_of_isProperHom (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hY : IsNoetherianSpace hZ Y)
    (hX : IsNoetherianSpace hZ X) (hf : IsProperHom f) : IsNoethSepFpHom hZ f :=
  ⟨hY, hX, hf.1, isFinitePresentation_of_isFiniteType B S hS Y.2 X.2 f.hom hX.2.2 hf.2.1
    (isQuasiSeparated_of_isSeparated B S hS hf.1)⟩

/-- **The relative dual of a relatively perfect pseudo-coherent object is in `D^b_coh`** (GL26,
proofs of Propositions 9.3 and 9.6: "follows from Lemmas 5.15 and 5.3"): for `p : W ⟶ X` proper
between Noetherian algebraic spaces and `E ∈ D_qc(W)` pseudo-coherent and `p`-perfect,
`𝐑𝓗om(E, p^×𝒪_X) ∈ D^b_coh(W)` (`𝐑𝓗om` for any coherator `adjW`, Lemma 2.11).

Proof (module docstring): `p^×𝒪 ≅ p^!𝒪` (Lemma 2.22) lies in `D^+_coh` (Lemma 5.15,
`SpacesVerified.Duality.dplusCoh_upperShriek_obj`); `E` is `p`-quasi-perfect (Proposition 6.2);
Lemma 5.3 (2) and (3) (`SpacesVerified.isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc`).
-/
theorem dbCoh_qcHom_upperTimes_structure
    {hZ : B.Contains (⊤_ Scheme.{u})} {W X : AlgebraicSpaces B S hS} (p : W ⟶ X)
    (hX : IsNoetherianSpace hZ X) (hW : IsNoetherianSpace hZ W) (hpp : IsProperHom p)
    (hp : IsQcqsHom hZ p) {Q : D B S hS W ⥤ (Dqc W).FullSubcategory} (adjW : (Dqc W).ι ⊣ Q)
    (E : (Dqc W).FullSubcategory) (hEpc : IsPseudoCoherent W E.obj)
    (hErp : IsRelativelyPerfect p E.obj) :
    DbCoh W ((qcHom adjW E).obj ((upperTimes p hp).obj
      (QuasiPerfectRest.structureQcObj X))).obj := by
  have hpN := isNoethSepFpHom_of_isProperHom hZ hW hX hpp
  let c := Compactification.ofIsProper p hpp
  -- `p^×𝒪 ≅ p^!𝒪` (Lemma 2.22) lies in `D^+_coh` (Lemma 5.15)
  obtain ⟨e⟩ := nonempty_upperTimes_iso_upperShriek_of_isProperHom
    hpN hpp c
  let O := QuasiPerfectRest.structureQcObj X
  let ω := (upperTimes p hp).obj O
  have hω : Coherence.DplusCoh _ ω.obj :=
    Reflexive.dplusCoh_of_iso ((Dqc _).ι.mapIso (e.app O)).symm
      (SpacesVerified.Duality.dplusCoh_upperShriek_obj hZ hpN c O
        (Reflexive.structureQcObj_mem_dplusCoh hZ hX))
  -- `E` is `p`-quasi-perfect (Proposition 6.2, Stacks 08IK)
  have hqp : IsQuasiPerfect p E.obj :=
    (Spaces.Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ _ hX hW hpp E.obj
        (dminusCoh_of_isPseudoCoherent hZ hW E.property hEpc)).1.1 hErp
  -- `R𝓗om(E, p^×𝒪) ∈ D^b_coh` (Lemma 5.3 (2), (3))
  have hDb : Dbqc _ (sheafHomObj E.obj ω.obj) :=
    QuasiPerfect.dbqc_sheafHomObj_upperTimes_structureSheafQc p hp hX.1 hqp hEpc
  have hDpc : IsPseudoCoherent _ (sheafHomObj E.obj ω.obj) :=
    SpacesVerified.isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc p hp hX.1 hqp hEpc hW
      hω.2
  -- Lemma 2.11: `i𝐑𝓗om(E, p^×𝒪) ≅ R𝓗om(E, p^×𝒪)`
  let ε := @asIso _ _ _ _ (adjW.counit.app (sheafHomObj E.obj ω.obj))
    (isIso_counit_app_of_mem adjW hDb.2)
  exact ⟨Perfectness.dbqc_of_iso ε.symm hDb, isPseudoCoherent_of_iso ε.symm hDpc⟩

/-! ### Corollary 9.4 -/

set_option maxHeartbeats 800000 in
-- Elaborating this proof (large instance terms) exceeds the default limits.
set_option maxRecDepth 8000 in
/-- **Corollary 9.4** (`cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh`), for
every right adjoint of `Φ_K`.  Let `S'` be a Noetherian algebraic space, `f_i : Y_i ⟶ S'` proper
morphisms and `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively perfect over `Y₂`.  For every
functor `F : D_qc(Y₁) ⥤ D_qc(Y₂)` representing `Φ_K` on `D_qc` (`F ⋙ ι ≅ ι ⋙ Φ_K`) and every right
adjoint `R` of `F`, `R(D^b_coh(Y₂)) ⊆ D^b_coh(Y₁)`.

Holds without flatness of the `f_i` and without relative perfectness of `K` over `Y₁`; implies the
printed statement. Right adjoints are unique up to isomorphism and `D^b_coh` is closed under
isomorphisms, so this is GL26's statement about the right adjoint `Φ_{K^r}` of Proposition 9.3 (1)
without naming the kernel `K^r` (the form for `Φ_{K^r}` is
`Spaces.BaseChangeAdjoints.dbCoh_obj_of_rightAdjointKernel`). Proof (module
docstring): Proposition 5.12 identifies `R` with `A ↦ R(f'₂)_*(K^r ⊗^L L(f'₁)^*A)`; `K^r` is
pseudo-coherent (`dbCoh_qcHom_upperTimes_structure`) and `f'₁`-quasi-perfect (Lemma 5.10), hence
`f'₁`-perfect (Proposition 6.2); then the argument of Proposition 6.8, (1) ⇒ (2), for the transform
from `Y₂` to `Y₁`.

Source statement: "Let $f_i\colon Y_i\to S$ be proper flat morphisms of Noetherian algebraic
spaces with $i=1,2$.  Suppose $K\in D_{\operatorname{qc}}(Y_1\times_{S} Y_2)$ is pseudocoherent
and relatively perfect over each $Y_i$.  The integral transform $\Phi_{K^r}\colon
D_{\operatorname{qc}}(Y_2)\to D_{\operatorname{qc}}(Y_1)$ from \Cref{prop:right_adjoint_pullback1}
restricts to $D^b_{\operatorname{coh}}$.  Therefore, $\Phi_K\dashv\Phi_{K^r}$ on
$D^b_{\operatorname{coh}}$."  The adjunction on `D^b_coh` is
`Spaces.BaseChangeAdjoints.exists_adjunction_dbCoh_rightAdjointKernel`. -/
@[paper GL26 "cor:relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh"
  "for every right adjoint of Φ_K"]
theorem dbCoh_obj_of_adjunction_transformOver (hZ : B.Contains (⊤_ Scheme.{u}))
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (K : D B S hS (pullback f₁ f₂)) (hKq : Dqc _ K) (hKpc : IsPseudoCoherent _ K)
    (h2 : IsRelPerfOverSnd f₁ f₂ K) (F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory)
    (e : F ⋙ (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ K)
    (R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory) (adj : F ⊣ R)
    (A : (Dqc Y₂).FullSubcategory) (hA : DbCoh Y₂ A.obj) : DbCoh Y₁ (R.obj A).obj := by
  have hY₁ := isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hp₁ := isQcqsHom_fst hZ f₁ f₂ hY₁ hW hf₂
  have hp₂ := isQcqsHom_snd hZ f₁ f₂ hY₂ hW hf₁
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  let adjZ := coheratorAdj hZ _ hW.1 hW.2.1
  let adjY₂ := coheratorAdj hZ Y₂ hY₂.1 hY₂.2.1
  have hKm : DminusCoh _ K := dminusCoh_of_isPseudoCoherent hZ hW hKq hKpc
  have hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K :=
    (Spaces.Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ _ hY₂ hW
        (isProperHom_snd hf₁) K hKm).1.1 h2
  -- Proposition 5.12 at `G = 𝒪`: the right adjoint is `Φ_{K'}`
  have h512 := isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect
    (pullback.snd f₁ f₂) hp₂ hY₂.1 adjZ adjY₂ Kq hqp
    (QuasiPerfectRest.structureQcObj Y₂)
  have h512' : ∀ A, IsIso (tensorComparisonQc
      (pullback.snd f₁ f₂) hp₂ adjZ Kq (QuasiPerfectRest.structureQcObj Y₂) A) := fun A =>
    NatIso.isIso_app_of_isIso (tensorComparisonQcNatTrans
      (pullback.snd f₁ f₂) hp₂ adjZ Kq (QuasiPerfectRest.structureQcObj Y₂)) A
  let K' := (qcHom adjZ Kq).obj ((upperTimes (pullback.snd f₁ f₂) hp₂).obj
    (QuasiPerfectRest.structureQcObj Y₂))
  let adj₀ := transformAdjOfIso (pullback.fst f₁ f₂)
    (pullback.snd f₁ f₂) (hp₂ := hp₂) adjZ Kq hp₁.qc hp₁.qs
    h512' K' (Iso.refl _)
  let iF : F ≅ transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂.qc hp₂.qs
      Kq := (((Dqc Y₂).fullyFaithfulι.whiskeringRight _).preimageIso e)
  let iR := adj.rightAdjointUniq (adj₀.ofNatIsoLeft iF.symm)
  refine (DbCoh Y₁).prop_of_iso ((Dqc Y₁).ι.mapIso (iR.app A)).symm ?_
  change DbCoh Y₁ ((push (pullback.fst f₁ f₂)).obj
    (tensorObj K'.obj ((pull (pullback.snd f₁ f₂)).obj A.obj)))
  -- `K'` is `f'₁`-perfect: Lemma 5.10 and Proposition 6.2
  have hK'pc := (dbCoh_qcHom_upperTimes_structure (pullback.snd f₁ f₂) hY₂ hW
    (isProperHom_snd hf₁) hp₂ adjZ Kq hKpc h2).2
  have hB := isQuasiPerfect_sheafHomObj_upperTimes_of_perf
    (pullback.snd f₁ f₂) hp₂ hY₂.1 hqp hKpc
    (QuasiPerfectRest.structureQcObj Y₂) (perf_structureObj Y₂)
  have hK'qp : IsQuasiPerfect (pullback.snd f₁ f₂) K'.obj :=
    isQuasiPerfect_of_iso
      (@asIso _ _ _ _ (adjZ.counit.app _) (isIso_counit_app_of_mem adjZ hB.1)).symm hB
  have hK'rel : IsRelativelyPerfect (pullback.snd f₁ f₂) K'.obj :=
    (Spaces.Properness.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ _ hY₂ hW
        (isProperHom_snd hf₁) _
      (dminusCoh_of_isPseudoCoherent hZ hW K'.property hK'pc)).1.2 hK'qp
  have hT' : DbCoh _ (tensorObj K'.obj ((pull (pullback.snd f₁ f₂)).obj A.obj)) :=
    ⟨hK'rel.2 A.obj hA.1, isPseudoCoherent_tensorObj hZ hW
      K'.property hK'pc
        (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ A.obj
        hA.1.2) (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ A.obj
          hA.2)⟩
  exact dbCoh_push_of_isProper hZ (pullback.fst f₁ f₂) hY₁
    (isProperHom_fst hf₂) hT'

end RelativeFM.Spaces.BaseChangeAdjoints
