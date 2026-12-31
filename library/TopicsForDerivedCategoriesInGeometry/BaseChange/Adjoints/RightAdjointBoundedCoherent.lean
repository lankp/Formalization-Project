/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Triangulated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.Converse
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectnessCoincide
public import TopicsForDerivedCategoriesInGeometry.Duality.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.Transform
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Involution
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Adjoint
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.DualRelativelyPerfect
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperShriekPullback

/-!
# The kernel of the right adjoint of an integral transform is bounded coherent

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9
(`sec:base_change_for_adjoints`).

## Main results

* `dbCoh_qcHom_upperTimes_structure`: for `p : W ⟶ X` proper between Noetherian algebraic spaces
  and `E ∈ D_qc(W)` pseudo-coherent and `p`-perfect, `𝐑𝓗om(E, p^×𝒪_X) ∈ D^b_coh(W)`.  At
  `p = p₂ : Y₁ ×_{S'} Y₂ ⟶ Y₂` this says that the kernel `K^r = 𝐑𝓗om(K, (p₂)^!𝒪_{Y₂})` of
  Proposition 9.3 (1) (`prop:right_adjoint_pullback1`) is bounded and pseudo-coherent.
* `isQcqsHom_fst`, `isQcqsHom_snd`: the projections of `Y₁ ×_{S'} Y₂` are quasi-compact
  quasi-separated morphisms of quasi-compact quasi-separated spaces.
* `isNoethSepFpHom_of_isProperHom`: a proper morphism of Noetherian spaces is separated of finite
  presentation.

That `Φ_{K^r}` preserves `D^b_coh` (Corollary 9.4) is in
`FourierMukaiTheory/BaseChange/Adjoints/AdjointKernel.lean`.

## Implementation notes

`p` is separated of finite presentation (AxiomMath's `isFinitePresentation_of_isFiniteType`), so
`p^×𝒪 ≅ p^!𝒪` for proper `p` (Lemma 2.22), and this lies in `D^+_coh` (Lemma 5.15,
`Duality.dplusCoh_upperShriek_obj`).  The relatively perfect `E` is `p`-quasi-perfect
(Proposition 6.2, `BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), so
`R𝓗om(E, p^×𝒪)` is bounded with coherent cohomology (Lemma 5.3), and so is `𝐑𝓗om(E, p^×𝒪)`, its
coherator (Lemma 2.11).  `f^!` is written `f^×` for proper `f`, and `𝐑𝓗om(K, -)` is
`qcHom adjZ K` for a coherator `adjZ`.

## References

* [GL26] Propositions 6.2 and 9.3, Corollary 9.4, Lemmas 2.11, 2.22, 5.3 and 5.15.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 06G4, 08IK.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.RelativelyPerfect

open DCAG.AlgebraicSpace DCAG.Duality DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Helpers -/

section Helpers

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'}
  {f₂ : Y₂ ⟶ S'}

variable (f₁ f₂) in
/-- The first projection of `Y₁ ×_{S'} Y₂` is a quasi-compact quasi-separated morphism of
quasi-compact quasi-separated spaces when `f₂` is proper and `Y₁`, `Y₁ ×_{S'} Y₂` are
Noetherian. -/
theorem isQcqsHom_fst (hY₁ : IsNoetherianSpace Y₁) (hW : IsNoetherianSpace (pullback f₁ f₂))
    (hf₂ : IsProperHom f₂) : IsQcqsHom (pullback.fst f₁ f₂) :=
  ⟨hW.1, hW.2.1, hY₁.2.1, isQuasiCompact_of_isProper (isProperHom_fst hf₂),
    isQuasiSeparated_of_isProper (isProperHom_fst hf₂)⟩

variable (f₁ f₂) in
/-- The second projection of `Y₁ ×_{S'} Y₂` is a quasi-compact quasi-separated morphism of
quasi-compact quasi-separated spaces when `f₁` is proper and `Y₂`, `Y₁ ×_{S'} Y₂` are
Noetherian. -/
theorem isQcqsHom_snd (hY₂ : IsNoetherianSpace Y₂) (hW : IsNoetherianSpace (pullback f₁ f₂))
    (hf₁ : IsProperHom f₁) : IsQcqsHom (pullback.snd f₁ f₂) :=
  ⟨hW.1, hW.2.1, hY₂.2.1, isQuasiCompact_of_isProper (isProperHom_snd hf₁),
    isQuasiSeparated_of_isProper (isProperHom_snd hf₁)⟩

end Helpers

/-! ### The kernel of the right adjoint -/

/-- A proper morphism of algebraic spaces with Noetherian target and source is a 1-morphism of
`(Sp/S)_{Noeth,sep,fp}`: proper morphisms are separated and of finite type, and a quasi-separated
morphism of finite type into a locally Noetherian space is of finite presentation (Stacks 06G4,
AxiomMath's `isFinitePresentation_of_isFiniteType`). -/
theorem isNoethSepFpHom_of_isProperHom
    {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hY : IsNoetherianSpace Y)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) : IsNoethSepFpHom f :=
  ⟨hY, hX, hf.1, isFinitePresentation_of_isFiniteType B S hS Y.2 X.2 f.hom hX.2.2 hf.2.1
    (isQuasiSeparated_of_isSeparated B S hS hf.1)⟩

/-- **The relative dual of a relatively perfect pseudo-coherent object is in `D^b_coh`** (GL26,
proofs of Propositions 9.3 and 9.6): for `p : W ⟶ X` proper
between Noetherian algebraic spaces and `E ∈ D_qc(W)` pseudo-coherent and `p`-perfect,
`𝐑𝓗om(E, p^×𝒪_X) ∈ D^b_coh(W)` (`𝐑𝓗om` for any coherator `adjW`).

The complex `p^×𝒪_X ≅ p^!𝒪_X` lies in `D^+_coh(W)`, and `E` is quasi-perfect relative to `p`; hence
the dual is bounded with coherent cohomology. -/
theorem dbCoh_qcHom_upperTimes_structure
    {W X : AlgebraicSpaces B S hS} (p : W ⟶ X)
    (hX : IsNoetherianSpace X) (hW : IsNoetherianSpace W) (hpp : IsProperHom p)
    (hp : IsQcqsHom p) {Q : D B S hS W ⥤ (Dqc W).FullSubcategory} (adjW : (Dqc W).ι ⊣ Q)
    (E : (Dqc W).FullSubcategory) (hEpc : AlgebraicSpace.IsPseudoCoherent W E.obj)
    (hErp : RelativelyPerfect.IsRelativelyPerfect p E.obj) :
    DbCoh W ((qcHom adjW E).obj ((upperTimes p hp).obj
      (IntegralTransform.structureQcObj X))).obj := by
  have hpN := isNoethSepFpHom_of_isProperHom hW hX hpp
  let c := Compactification.ofIsProper p hpp
  -- `p^×𝒪 ≅ p^!𝒪` (Lemma 2.22) lies in `D^+_coh` (Lemma 5.15)
  obtain ⟨e⟩ := nonempty_upperTimes_iso_upperShriek_of_isProperHom
    hpN hpp c
  let O := IntegralTransform.structureQcObj X
  let ω := (upperTimes p hp).obj O
  have hω : AlgebraicSpace.DplusCoh _ ω.obj :=
    Reflexivity.dplusCoh_of_iso ((Dqc _).ι.mapIso (e.app O)).symm
      (DCAG.Duality.dplusCoh_upperShriek_obj hpN c O
        (Reflexivity.structureQcObj_mem_dplusCoh hX))
  -- `E` is `p`-quasi-perfect (Proposition 6.2, Stacks 08IK)
  have hqp : IsQuasiPerfect p E.obj :=
    (DCAG.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh _ hX hW hpp E.obj
        (dminusCoh_of_isPseudoCoherent hW E.property hEpc)).1.1 hErp
  -- `R𝓗om(E, p^×𝒪) ∈ D^b_coh` (Lemma 5.3 (2), (3))
  have hDb : Dbqc _ (sheafHomObj E.obj ω.obj) :=
    RelativelyQuasiPerfect.dbqc_sheafHomObj_upperTimes_structureQcObj p hp hX.1 hqp hEpc
  have hDpc : AlgebraicSpace.IsPseudoCoherent _ (sheafHomObj E.obj ω.obj) :=
    RelativelyQuasiPerfect.isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj p hp hX.1 hqp
      hEpc hW
      hω.2
  -- Lemma 2.11: `i𝐑𝓗om(E, p^×𝒪) ≅ R𝓗om(E, p^×𝒪)`
  let ε := @asIso _ _ _ _ (adjW.counit.app (sheafHomObj E.obj ω.obj))
    (isIso_counit_app_of_mem adjW hDb.2)
  exact ⟨Perfectness.dbqc_of_iso ε.symm hDb, isPseudoCoherent_of_iso ε.symm hDpc⟩

end DCAG.BaseChange
