/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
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
# The kernel of the right adjoint of an integral transform is bounded coherent

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9
(`sec:base_change_for_adjoints`).

## Main results

* `dbCoh_qcHom_upperTimes_structure`: for `p : W ⟶ X` proper between Noetherian algebraic spaces
  and `E ∈ D_qc(W)` pseudo-coherent and `p`-perfect, `𝐑𝓗om(E, p^×𝒪_X) ∈ D^b_coh(W)`.  At
  `p = p₂ : Y₁ ×_{S'} Y₂ ⟶ Y₂` this says that the kernel `K^r = 𝐑𝓗om(K, (p₂)^!𝒪_{Y₂})` of
  Proposition 9.3 (1) (`prop:right_adjoint_pullback1`) is bounded and pseudo-coherent.
* Helpers used here and by Lemma 10.9: `D^b_coh` is closed under isomorphisms and lies in `D_qc`;
  the projections of `Y₁ ×_S Y₂` are quasi-compact quasi-separated morphisms of qcqs spaces.

Corollary 9.4 is in `FourierMukai/BaseChange/Adjoints/AdjointKernel.lean`.

## Implementation notes

`p` is separated of finite presentation (Stacks 06G4, AxiomMath's
`isFinitePresentation_of_isFiniteType`); with the trivial compactification `p = p ∘ 𝟙`, Lemma 2.22
gives `p^×𝒪 ≅ p^!𝒪`, which lies in `D^+_coh` by Lemma 5.15
(`Duality.dplusCoh_upperShriek_obj`).  `E` is `p`-quasi-perfect (Proposition 6.2 and Stacks
08IK), so Lemma 5.3 (2) and (3) give `R𝓗om(E, p^×𝒪) ∈ D^b_coh`, and Lemma 2.11 carries this to
`𝐑𝓗om(E, p^×𝒪)`.  `f^!` is written `f^×` for proper `f` (Lemma 2.22), and `𝐑𝓗om(K, -)` is
`qcHom adjZ K` for a coherator `adjZ` (Lemma 2.11).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.RelativelyPerfect

open FourierMukai.AlgebraicSpace FourierMukai.Duality FourierMukai.IntegralTransform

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
`Duality.dplusCoh_upperShriek_obj`); `E` is `p`-quasi-perfect (Proposition 6.2);
Lemma 5.3 (2) and (3)
(`RelativelyQuasiPerfect.isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc`).
-/
theorem dbCoh_qcHom_upperTimes_structure
    {hZ : B.Contains (⊤_ Scheme.{u})} {W X : AlgebraicSpaces B S hS} (p : W ⟶ X)
    (hX : IsNoetherianSpace hZ X) (hW : IsNoetherianSpace hZ W) (hpp : IsProperHom p)
    (hp : IsQcqsHom hZ p) {Q : D B S hS W ⥤ (Dqc W).FullSubcategory} (adjW : (Dqc W).ι ⊣ Q)
    (E : (Dqc W).FullSubcategory) (hEpc : AlgebraicSpace.IsPseudoCoherent W E.obj)
    (hErp : RelativelyPerfect.IsRelativelyPerfect p E.obj) :
    DbCoh W ((qcHom adjW E).obj ((upperTimes p hp).obj
      (IntegralTransform.structureQcObj X))).obj := by
  have hpN := isNoethSepFpHom_of_isProperHom hZ hW hX hpp
  let c := Compactification.ofIsProper p hpp
  -- `p^×𝒪 ≅ p^!𝒪` (Lemma 2.22) lies in `D^+_coh` (Lemma 5.15)
  obtain ⟨e⟩ := nonempty_upperTimes_iso_upperShriek_of_isProperHom
    hpN hpp c
  let O := IntegralTransform.structureQcObj X
  let ω := (upperTimes p hp).obj O
  have hω : AlgebraicSpace.DplusCoh _ ω.obj :=
    Reflexivity.dplusCoh_of_iso ((Dqc _).ι.mapIso (e.app O)).symm
      (FourierMukai.Duality.dplusCoh_upperShriek_obj hZ hpN c O
        (Reflexivity.structureQcObj_mem_dplusCoh hZ hX))
  -- `E` is `p`-quasi-perfect (Proposition 6.2, Stacks 08IK)
  have hqp : IsQuasiPerfect p E.obj :=
    (FourierMukai.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh hZ _ hX hW hpp E.obj
        (dminusCoh_of_isPseudoCoherent hZ hW E.property hEpc)).1.1 hErp
  -- `R𝓗om(E, p^×𝒪) ∈ D^b_coh` (Lemma 5.3 (2), (3))
  have hDb : Dbqc _ (sheafHomObj E.obj ω.obj) :=
    RelativelyQuasiPerfect.dbqc_sheafHomObj_upperTimes_structureSheafQc p hp hX.1 hqp hEpc
  have hDpc : AlgebraicSpace.IsPseudoCoherent _ (sheafHomObj E.obj ω.obj) :=
    RelativelyQuasiPerfect.isPseudoCoherent_sheafHomObj_upperTimes_structureSheafQc p hp hX.1 hqp
      hEpc hW
      hω.2
  -- Lemma 2.11: `i𝐑𝓗om(E, p^×𝒪) ≅ R𝓗om(E, p^×𝒪)`
  let ε := @asIso _ _ _ _ (adjW.counit.app (sheafHomObj E.obj ω.obj))
    (isIso_counit_app_of_mem adjW hDb.2)
  exact ⟨Perfectness.dbqc_of_iso ε.symm hDb, isPseudoCoherent_of_iso ε.symm hDpc⟩

end FourierMukai.BaseChange
