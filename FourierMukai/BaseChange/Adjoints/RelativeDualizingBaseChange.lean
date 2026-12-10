/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.BaseChange.Adjoints.RelativeDual
import FourierMukai.BaseChange.Adjoints.MonoidalBaseChange
import FourierMukai.BaseChange.Adjoints.InternalHomBaseChange
import FourierMukai.Reflexivity.QcBridge
import FourierMukai.Reflexivity.Pullback
import FourierMukai.RelativelyQuasiPerfect.UpperShriekPullbackPerfect
import FourierMukai.BaseChange.Adjoints.PullbackGenerator
import FourierMukai.RelativelyQuasiPerfect.Involution
import FourierMukai.BaseChange.Properness.PreservesPerfect
import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.NonVacuity

/-!
# GL26 Lemma 9.2 (`lem:base_change_relative_dualizing_complex`)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9, **Lemma
9.2** (`lem:base_change_relative_dualizing_complex`): the steps of GL26's proof that concern the
morphism `θ_E` itself (`relativeDualBaseChange`) and the adjunctions of `dqcPullPushData` on `D_qc`,
in the form required by the categorical core `isIso_map_of_evaluation`
(`InternalHomBaseChange.lean`).

## Main results

* `pullMonoidal_μ`: the tensorator of `Lg^*` (`pullMonoidal`) is the inverse of Stacks 07A4.
* `homEquiv_symm_qcHomPullbackMap`: the pullback–Hom morphism of GL26 Lemma 2.16 (Stacks 08JF) is
  adjoint to `Lg^*𝐑𝓗om(E, G) ⊗ Lg^*E ≅ Lg^*(𝐑𝓗om(E, G) ⊗ E) ⟶ Lg^*G`.
* `homEquiv_symm_relativeDualBaseChange`: **`θ_E` is adjoint to**
  `L(g')^*𝐑𝓗om(E, f^×𝒪) ⊗ L(g')^*E ⟶ L(g')^*f^×𝒪 ⟶ (f')^×Lg^*𝒪 ≅ (f')^×𝒪`, the property of `θ_E`
  used in GL26's diagram `diag:relative_dual_base_change_compatibility`.
* `adj_eq_pullQcPushQcAdj`, `isIso_projectionFormulaMap_dqcPullPushData`: the adjunction
  `Lf^* ⊣ Rf_*` of `dqcPullPushData` is `pullQcPushQcAdj`, so its projection maps are invertible
  (Stacks 08IN).
* `isIso_pushQc_map_relativeDualBaseChange`: **`Rf'_*(θ_K)` is an isomorphism** for `K` with
  `Rf_*K` perfect (`isIso_map_of_mates`).  The proof does not use Lemma 9.1 (`β_□` is not assumed
  invertible).
* `isIso_pushQc_map_whiskerRight_relativeDualBaseChange`: **`Rf'_*(θ_E ⊗ L(g')^*P₀)` is an
  isomorphism** for perfect `P₀` with `Rf_*K` perfect, `K = P₀^∨ ⊗ E`: it identifies with
  `Rf'_*(θ_K)` (`isIso_map_whiskerRight_of_isIso_map`).
* `isIso_relativeDualBaseChange_of_pullbackCompactGenerator`: **Lemma 9.2**
  (`RelativeDualBaseChangeStatement`) from Lemma A.7 (`PullbackCompactGeneratorStatement`) and Lemma
  5.7 (`Properness.IsQuasiPerfectOfIsRelativelyPerfectStatement`), both proved in
  `FourierMukaiFull`: twist by the pullback of a compact generator and apply Lemma 5.13
  (`isIso_of_isIso_pushTensor`). Lemma 9.1 is not used.

## Proof (GL26's)

A compact generator `P₀` of `D_qc(Y)` (perfect, Stacks 09M8) is pulled back to the compact
generator `L(g')^*P₀` of `D_qc(Y')` (Lemma A.7); by Lemma 5.13 (`lem:zero_iff_pushforward_zero`) it
suffices that `Rf'_*(θ_E ⊗^L L(g')^*P₀)` is invertible.  With `K = P₀^∨ ⊗^L E`, `Rf_*K` is perfect
(Lemma 5.7, `lem:f_perf_implies_perf_preserved`), `θ_E ⊗^L L(g')^*P₀` identifies with `θ_K`, and
`Rf'_*(θ_K)` is invertible: `Lg^*Rf_*𝐑𝓗om(K, f^×𝒪)` and `Rf'_*𝐑𝓗om(L(g')^*K, (f')^×𝒪)` are internal
Homs from `Lg^*Rf_*K` to `𝒪_{X'}` compatibly with `θ_K` (the relative cup product as the lax
monoidal structure of `Rf_*`, `θ_□` the mate of a monoidal isomorphism, and the trace compatibility
`mateEquiv_inv_trace` from `β` being the mate of `θ_□⁻¹`).  `β_{f,g}(𝒪_S)` is not assumed
invertible.

## Inputs

Those of `RelativeDual.lean`, `Mates.PullTensorAssocInput`, `Mates.PullTensorBraidingInput`,
`Mates.PullTensorCompInput`, `BaseChange.CompIsoAgreeInput`, `BaseChange.Tag08INInput`,
`Mates.TensorHomDiagonalPerfectInput`, `Spaces.Tag0A8AInput`; for
`isIso_relativeDualBaseChange_of_pullbackCompactGenerator` those of
`BoxGeneration.exists_isCompactGeneratorQc`, `isCompactGeneratorQc_pullQc` and
`QuasiPerfectRest.isIso_of_isIso_pushTensor`.  Premises (statements, not inputs): Lemma A.7 and
Lemma 5.7.

## Non-vacuity

`FourierMukai/BaseChange/Adjoints/NonVacuity.lean` (`isIso_relativeDualBaseChange_nonVacuity`): the
identity square of a
quasi-compact quasi-separated space with coherators satisfies the hypotheses.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space RelativeFM.BaseChangeMates
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace RelativeFM.Spaces.BaseChangeAdjoints

open RelativeFM.Spaces.Mates RelativeFM.Spaces.BaseChange RelativeFM.Spaces.Kernels
  RelativeFM.Spaces.QuasiPerfectRest RelativeFM.Spaces.Reflexive

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (hassoc : PullTensorAssocInput B S hS)

/-- The tensorator of the monoidal functor `Lg^*` (`pullMonoidal`) is the inverse of the
isomorphism of Stacks 07A4. -/
theorem pullMonoidal_μ {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X) (K L : D B S hS X) :
    letI := monoidalD X; letI := monoidalD X'; letI := pullMonoidal hassoc g
    μ (pull g) K L = (pullTensor g K L).inv := by
  let := monoidalD X; let := monoidalD X'; let := pullMonoidal hassoc g
  have h := Monoidal.μ_δ (pull g) K L
  rw [pullMonoidal_δ] at h
  exact (Iso.comp_hom_eq_id (pullTensor g K L)).1 h

-- The unifier needs a deeper recursion to match `pullQc` with `pull` in `D_qc` (as in
-- `Reflexive.QcBridge`).
set_option maxRecDepth 10000 in
/-- **The pullback–Hom morphism of GL26 Lemma 2.16 (Stacks 08JF) is adjoint to the pullback of the
evaluation**: under `- ⊗ Lg^*E ⊣ 𝐑𝓗om(Lg^*E, -)` on `D_qc(X')`, `qcHomPullbackMap` is adjoint to
`Lg^*𝐑𝓗om(E, G) ⊗ Lg^*E ≅ Lg^*(𝐑𝓗om(E, G) ⊗ E) ⟶ Lg^*G` (the tensorator of `pullQcMonoidal`
followed by `Lg^*` of the evaluation).  From AxiomMath's description of the map of Stacks 08I3
(`Reflexive.transpose_pull_map_comp`). -/
theorem homEquiv_symm_qcHomPullbackMap {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    {QX' : D B S hS X' ⥤ (Dqc X').FullSubcategory} (adjX' : (Dqc X').ι ⊣ QX')
    (E G : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X; letI := monoidalDqc X'
    letI := pullQcMonoidal hassoc g
    ((tensorQcRightQcHomAdj adjX' ((pullQc g).obj E)).homEquiv _ _).symm
        (qcHomPullbackMap g adjX adjX' E G) =
      μ (pullQc g) ((qcHom adjX E).obj G) E ≫
        (pullQc g).map ((tensorQcRightQcHomAdj adjX E).counit.app G) := by
  let := monoidalDqc X; let := monoidalDqc X'
  let := pullQcMonoidal hassoc g
  apply (Dqc X').ι.map_injective
  rw [ι_map_homEquiv_symm]
  erw [qcHomPullbackMap_comp_counit]
  change transpose _ = _
  erw [transpose_pull_map_comp]
  have h1 : transpose (adjX.counit.app (sheafHomObj E.obj G.obj)) =
      (Dqc X).ι.map ((tensorQcRightQcHomAdj adjX E).counit.app G) := by
    rw [ι_map_counit_tensorQcRightQcHomAdj, transpose, Adjunction.homEquiv_counit]
    rfl
  have h2 : (μ (pullQc g) ((qcHom adjX E).obj G) E).hom =
      (pullTensor g ((qcHom adjX E).obj G).obj E.obj).inv :=
    pullMonoidal_μ hassoc g _ _
  rw [h1]
  change _ = (μ (pullQc g) ((qcHom adjX E).obj G) E).hom ≫ _
  rw [h2]
  rfl

variable (h0E55 : Duality.Tag0E55Input B S hS)
  {hZ : B.Contains (⊤_ Scheme.{u})}
  {Y X X' Y' : Sp B S hS hZ} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (sq : IsPullback g'.hom f'.hom f.hom g.hom)
  (hθ : IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback sq)))
  {QY : D B S hS Y.obj ⥤ (Dqc Y.obj).FullSubcategory} (adjY : (Dqc Y.obj).ι ⊣ QY)
  {QY' : D B S hS Y'.obj ⥤ (Dqc Y'.obj).FullSubcategory} (adjY' : (Dqc Y'.obj).ι ⊣ QY')

/-- **The morphism `θ_E` of Lemma 9.2 is adjoint to the pulled-back evaluation followed by
`β_{f,g}(𝒪_S)`**: under `- ⊗ L(g')^*E ⊣ 𝐑𝓗om(L(g')^*E, -)` on `D_qc(Y')`,
`relativeDualBaseChange … E` is adjoint to
`L(g')^*𝐑𝓗om(E, f^×𝒪) ⊗ L(g')^*E ≅ L(g')^*(𝐑𝓗om(E, f^×𝒪) ⊗ E) ⟶ L(g')^*f^×𝒪 ⟶ (f')^×Lg^*𝒪 ≅
(f')^×𝒪`. -/
theorem homEquiv_symm_relativeDualBaseChange (E : (Dqc Y.obj).FullSubcategory) :
    letI := monoidalDqc Y.obj; letI := monoidalDqc Y'.obj
    letI := pullQcMonoidal hassoc g'.hom
    ((tensorQcRightQcHomAdj adjY' ((pullQc g'.hom).obj E)).homEquiv _ _).symm
        (relativeDualBaseChange h0E55 sq hθ adjY adjY' E) =
      μ (pullQc g'.hom)
          ((qcHom adjY E).obj ((upperTimes h0E55 f).obj (structureQcObj X.obj))) E ≫
        (pullQc g'.hom).map ((tensorQcRightQcHomAdj adjY E).counit.app
          ((upperTimes h0E55 f).obj (structureQcObj X.obj))) ≫
        (upperTimesBeta h0E55 sq hθ).app (structureQcObj X.obj) ≫
        (upperTimes h0E55 f').map (pullStructureQcIso g.hom).hom := by
  let := monoidalDqc Y.obj; let := monoidalDqc Y'.obj
  let := pullQcMonoidal hassoc g'.hom
  unfold relativeDualBaseChange
  rw [Adjunction.homEquiv_naturality_right_symm, homEquiv_symm_qcHomPullbackMap hassoc]
  exact Category.assoc _ _ _

/-- The adjunction `Lf^* ⊣ Rf_*` of `dqcPullPushData` on `D_qc` is `pullQcPushQcAdj` (both have the
counit of `D(𝒪)`). -/
theorem adj_eq_pullQcPushQcAdj {Y X : Sp B S hS hZ} (f : Y ⟶ X) :
    ((dqcPullPushData hZ).adj f : pullQc f.hom ⊣
      pushQc f.hom (isQcqsHom f).qc (isQcqsHom f).qs) =
      QuasiPerfect.pullQcPushQcAdj f.hom (isQcqsHom f).qc (isQcqsHom f).qs := by
  apply Adjunction.ext_counit
  ext M
  exact (QuasiPerfectRest.pullQcPushQcAdj_counit_app_hom f.hom _ _ M).symm

variable (hbraid : PullTensorBraidingInput B S hS) (h08IN : BaseChange.Tag08INInput B S hS)

include hassoc hbraid h08IN in
/-- **The projection maps of `Lk^* ⊣ Rk_*` on `D_qc`** (`dqcPullPushData`) are invertible (Stacks
08IN, `QuasiPerfectRest.isIso_projectionMapRight`; the adjunction is `pullQcPushQcAdj`,
`adj_eq_pullQcPushQcAdj`). -/
theorem isIso_projectionFormulaMap_dqcPullPushData {T U : Sp B S hS hZ} (k : T ⟶ U)
    (K : (Dqc T.obj).FullSubcategory) (Z : (Dqc U.obj).FullSubcategory) :
    letI := monoidalDqc T.obj; letI := monoidalDqc U.obj
    letI := pullQcMonoidal hassoc k.hom
    IsIso (MonoidalProjectionFormula.projectionFormulaMap (F := pullQc k.hom)
      (G := pushQc k.hom (isQcqsHom k).qc (isQcqsHom k).qs)
      ((dqcPullPushData hZ).adj k) K Z) := by
  let := monoidalDqc T.obj; let := monoidalDqc U.obj
  let := (symmetricDqc T.obj).toBraidedCategory
  let := (symmetricDqc U.obj).toBraidedCategory
  let := pullQcBraided hassoc hbraid k.hom
  have : ∀ (I : (Dqc T.obj).FullSubcategory) (L : (Dqc U.obj).FullSubcategory),
      IsIso (projectionMapRight (QuasiPerfect.pullQcPushQcAdj k.hom
        (isQcqsHom k).qc (isQcqsHom k).qs) I L) :=
    isIso_projectionMapRight hassoc hbraid h08IN k.hom _ _
  rw [adj_eq_pullQcPushQcAdj]
  exact isIso_projectionFormulaMap _ K Z

variable (hcomp : PullTensorCompInput B S hS) (hA : CompIsoAgreeInput B S hS)
  (hT : TensorHomDiagonalPerfectInput B S hS) (h0A8A : Tag0A8AInput B S hS)

set_option maxRecDepth 10000 in
include hassoc hbraid hcomp hA h08IN hT h0A8A in
/-- **GL26 Lemma 9.2, `R f'_*(θ_K)` is an isomorphism**
(`lem:base_change_relative_dualizing_complex`, the step of the proof through diagram
  `diag:relative_dual_base_change_compatibility`): for
`K ∈ D_qc(Y)` with `Rf_*K` perfect, `Rf'_*(θ_K)` is an isomorphism, where
`θ_K : L(g')^*𝐑𝓗om(K, f^×𝒪) ⟶ 𝐑𝓗om(L(g')^*K, (f')^×𝒪)` (`relativeDualBaseChange`).

GL26's argument: `Lg^*Rf_*𝐑𝓗om(K, f^×𝒪)` and `Rf'_*𝐑𝓗om(L(g')^*K, (f')^×𝒪)` are both internal Homs
from `Lg^*Rf_*K ≅ Rf'_*L(g')^*K` to `𝒪_{X'}` (fact (b): `Rf_*𝐑𝓗om(K, f^×𝒪)` is one from `Rf_*K` to
`𝒪_X`, with evaluation the cup product, the evaluation and the trace; fact (c): `Lg^*` preserves it,
`Rf_*K` being dualizable, Stacks 0FPV, `Mates.exactPairingDqc`), and `θ_{𝐑𝓗om} ≫ Rf'_*(θ_K)`
commutes with the evaluations (the cup product, the naturality of `θ_□`, and the trace compatibility
of `β_□ = mate(θ_□⁻¹)`, Stacks 0E5L); so it is invertible (fact (a)).  This is the categorical core
`isIso_map_of_mates` (`isIso_map_of_evaluation`) at the adjunctions `Lk^* ⊣ Rk_*` of
`dqcPullPushData` and `Rk_* ⊣ k^×` (`upperTimesAdj`), the monoidal `λ_□` of `dqcPullPushData`
(`isMonoidal_lam_qc`, so `θ_□ = mate(λ_□)` is monoidal), the internal Homs `𝐑𝓗om(K, f^×𝒪)` and
`𝐑𝓗om(L(g')^*K, (f')^×𝒪)` with their evaluations, and the description of `θ_K` by its adjoint
(`homEquiv_symm_relativeDualBaseChange`, Stacks 08JF).  The projection maps are invertible by Stacks
08IN (`isIso_projectionFormulaMap_dqcPullPushData`).  `β_□` is not assumed invertible. -/
theorem isIso_pushQc_map_relativeDualBaseChange (K : (Dqc Y.obj).FullSubcategory)
    (hK : Perf X.obj ((pushQc f.hom (isQcqsHom f).qc (isQcqsHom f).qs).obj K).obj) :
    IsIso ((pushQc f'.hom (isQcqsHom f').qc (isQcqsHom f').qs).map
      (relativeDualBaseChange h0E55 sq hθ adjY adjY' K)) := by
  let := monoidalDqc X.obj; let := monoidalDqc Y.obj
  let := monoidalDqc X'.obj; let := monoidalDqc Y'.obj
  let := (symmetricDqc X.obj).toBraidedCategory
  let := (symmetricDqc Y.obj).toBraidedCategory
  let := (symmetricDqc X'.obj).toBraidedCategory
  let := (symmetricDqc Y'.obj).toBraidedCategory
  let := pullQcBraided hassoc hbraid f.hom
  let := pullQcBraided hassoc hbraid f'.hom
  let := pullQcMonoidal hassoc g.hom
  let := pullQcMonoidal hassoc g'.hom
  let _ : ExactPairing ((pushQc f.hom (isQcqsHom f).qc (isQcqsHom f).qs).obj K)
      (Mates.dualQc h0A8A _ hK) :=
    Mates.exactPairingDqc hT h0A8A _ hK
  have := isIso_projectionFormulaMap_dqcPullPushData hassoc hbraid h08IN f
  have := isIso_projectionFormulaMap_dqcPullPushData hassoc hbraid h08IN f'
  have := isMonoidal_lam_qc hassoc hcomp hA (commSq_of_isPullback sq)
  exact isIso_map_of_mates (F := pullQc f.hom)
    (G := pushQc f.hom (isQcqsHom f).qc (isQcqsHom f).qs)
    ((dqcPullPushData hZ).adj f) (upperTimesAdj h0E55 f)
    (F' := pullQc f'.hom) (G' := pushQc f'.hom (isQcqsHom f').qc (isQcqsHom f').qs)
    ((dqcPullPushData hZ).adj f') (upperTimesAdj h0E55 f')
    (u := pullQc g.hom) (v := pullQc g'.hom)
    ((dqcPullPushData hZ).lam (commSq_of_isPullback sq)).hom hθ
    (pullStructureQcIso g.hom)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj adjY K) _)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj adjY' _) _)
    (relativeDualBaseChange h0E55 sq hθ adjY adjY' K)
    ((Adjunction.homEquiv_counit _ _ _ _).symm.trans
      (homEquiv_symm_relativeDualBaseChange hassoc h0E55 sq hθ adjY adjY' K))
    (Mates.dualQc h0A8A _ hK)

set_option maxRecDepth 10000 in
include hassoc hbraid hcomp hA h08IN hT in
/-- **GL26 Lemma 9.2, the twisted statement** (`lem:base_change_relative_dualizing_complex`): for a
perfect `P₀ ∈ D_qc(Y)` such that `Rf_*K` is perfect, `K = P₀^∨ ⊗ E`, `Rf'_*(θ_E ⊗ L(g')^*P₀)` is an
isomorphism.  GL26: as `P₀` is dualizable, `𝐑𝓗om(E, f^×𝒪) ⊗ P₀ ≅ 𝐑𝓗om(K, f^×𝒪)`, and similarly on
`Y'` for `L(g')^*P₀`; under these isomorphisms `θ_E ⊗ L(g')^*P₀` identifies with `θ_K`
(`isIso_map_whiskerRight_of_isIso_map`), and `Rf'_*(θ_K)` is an isomorphism
(`isIso_pushQc_map_relativeDualBaseChange`). -/
theorem isIso_pushQc_map_whiskerRight_relativeDualBaseChange (E : (Dqc Y.obj).FullSubcategory)
    (P₀ : (Dqc Y.obj).FullSubcategory) (hP₀ : Perf Y.obj P₀.obj)
    (hK : Perf X.obj ((pushQc f.hom (isQcqsHom f).qc (isQcqsHom f).qs).obj
      ((tensorQc (dualQc h0A8A P₀ hP₀)).obj E)).obj) :
    letI := monoidalDqc Y'.obj
    IsIso ((pushQc f'.hom (isQcqsHom f').qc (isQcqsHom f').qs).map
      (relativeDualBaseChange h0E55 sq hθ adjY adjY' E ▷
        (pullQc g'.hom).obj P₀)) := by
  let := monoidalDqc X.obj; let := monoidalDqc Y.obj
  let := monoidalDqc X'.obj; let := monoidalDqc Y'.obj
  let := (symmetricDqc X.obj).toBraidedCategory
  let := (symmetricDqc Y.obj).toBraidedCategory
  let := (symmetricDqc X'.obj).toBraidedCategory
  let := (symmetricDqc Y'.obj).toBraidedCategory
  let := pullQcBraided hassoc hbraid f.hom
  let := pullQcBraided hassoc hbraid f'.hom
  let := pullQcMonoidal hassoc g.hom
  let := pullQcMonoidal hassoc g'.hom
  let := Mates.exactPairingDqc hT h0A8A P₀ hP₀
  let _ : ExactPairing (dualQc h0A8A P₀ hP₀) P₀ := BraidedCategory.exactPairing_swap _ _
  exact isIso_map_whiskerRight_of_isIso_map (pullQc g'.hom)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj adjY E) _)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj adjY' _) _)
    (relativeDualBaseChange h0E55 sq hθ adjY adjY' E) _
    ((Adjunction.homEquiv_counit _ _ _ _).symm.trans
      (homEquiv_symm_relativeDualBaseChange hassoc h0E55 sq hθ adjY adjY' E))
    (dualQc h0A8A P₀ hP₀) P₀
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj adjY _) _)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj adjY' _) _)
    (relativeDualBaseChange h0E55 sq hθ adjY adjY'
      ((tensorQc (dualQc h0A8A P₀ hP₀)).obj E))
    ((Adjunction.homEquiv_counit _ _ _ _).symm.trans
      (homEquiv_symm_relativeDualBaseChange hassoc h0E55 sq hθ adjY adjY' _))
    (pushQc f'.hom (isQcqsHom f').qc (isQcqsHom f').qs)
    (isIso_pushQc_map_relativeDualBaseChange hassoc h0E55 sq hθ adjY adjY'
      hbraid h08IN hcomp hA hT h0A8A ((tensorQc (dualQc h0A8A P₀ hP₀)).obj E) hK)

variable (hsuppT : Supported.SupportTriangulatedInput B S hS)
  (h0AEC : Supported.Tag0AECInput B S hS) (h0AED : Supported.Tag0AEDInput B S hS)
  (h0GFD : Supported.Tag0GFDInput B S hS) (h09M8 : LP26.Tag09M8Input B S hS)
  (hPq : LP26.PerfectQcohInput B S hS) (hpb : LP26.PullbackSupportInput B S hS)
  (hpp : LP26.PerfectPullbackInput B S hS)

set_option maxRecDepth 10000 in
include hassoc hbraid h08IN hcomp hA hT h0A8A hsuppT h0AEC h0AED h0GFD h09M8 hPq hpp in
/-- **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`), from Lemma A.7
(`lem:pullback_compact_generator`, `PullbackCompactGeneratorStatement`) and Lemma 5.7
(`lem:f_perf_implies_perf_preserved`, `Properness.IsQuasiPerfectOfIsRelativelyPerfectStatement`):
for a fibered square `g' ≫ f = f' ≫ g` of Noetherian algebraic spaces with `f` proper and flat, `g`
quasi-affine and invertible base change map `θ_□`, and `E ∈ D^b_coh(Y)` `f`-perfect, the morphism
`θ_E : L(g')^*𝐑𝓗om(E, f^×𝒪_X) ⟶ 𝐑𝓗om(L(g')^*E, (f')^×𝒪_{X'})` is an isomorphism
(`RelativeDualBaseChangeStatement`).

GL26's proof.  Let `P₀` be a compact generator of `D_qc(Y)` (`exists_isCompactGeneratorQc`); it is
perfect (compact objects of `D_qc(Y)` are the perfect ones, Stacks 09M8), hence so is its dual
`P₀^∨` (Stacks 08JJ, `perf_dual`).  `E ∈ D^b_coh(Y)` is pseudo-coherent and `f`-perfect, so it is
`f`-quasi-perfect (Lemma 5.7, `f` proper and the spaces Noetherian), so `Rf_*(E ⊗ P₀^∨)` is
perfect, and `Rf_*(P₀^∨ ⊗ E)` by the symmetry of `⊗^L`.  Hence `Rf_*(P₀^∨ ⊗ E)` is dualizable
(Stacks 0FPV) and `Rf'_*(θ_E ⊗ L(g')^*P₀)` is invertible
(`isIso_pushQc_map_whiskerRight_relativeDualBaseChange`).
`g'` is quasi-affine (Stacks 03WO, AxiomMath's `IsQuasiAffineHom.of_isPullback`), so `L(g')^*P₀` is
a compact generator of `D_qc(Y')` (Lemma A.7, `isCompactGeneratorQc_pullQc`), and
`Rf'_*(- ⊗ L(g')^*P₀)` reflects isomorphisms (Lemma 5.13, `isIso_of_isIso_pushTensor`).

**The proof does not use Lemma 9.1**: `β_□` is not assumed invertible.  The flatness of `f` is not
used beyond the hypothesis `hθ` (`θ_□` invertible by flat base change, Stacks 08IR), as in GL26. -/
theorem isIso_relativeDualBaseChange_of_pullbackCompactGenerator (hA7 :
    PullbackCompactGeneratorStatement hpb)
    (h57 : Properness.IsQuasiPerfectOfIsRelativelyPerfectStatement (B := B) (S := S) (hS := hS)) :
    RelativeDualBaseChangeStatement h0E55 := by
  intro hZ Y X X' Y' f g f' g' sq hX hY _ _ hfp _ hg hθ QY adjY QY' adjY' E hE hrel
  obtain ⟨P, hP⟩ := BoxGeneration.exists_isCompactGeneratorQc hsuppT h0AEC h0AED h09M8 Y.obj
    Y.property.1 hZ Y.property.2
  let P₀ : (Dqc Y.obj).FullSubcategory := P
  have hP₀ : Perf Y.obj P₀.obj := (h09M8 hZ Y.obj Y.property.1 Y.property.2 P).1 hP.1
  have hqp : IsQuasiPerfect f.hom E.obj := h57 hZ f.hom hX hY hfp E.obj hE.2 hrel
  have hK : Perf X.obj ((pushQc f.hom (isQcqsHom f).qc (isQcqsHom f).qs).obj
      ((tensorQc (dualQc h0A8A P₀ hP₀)).obj E)).obj :=
    RingedSite.IsPerfect.of_iso _ (hqp.2 _ (perf_dual hP₀))
      ((push f.hom).mapIso (((tensorBraiding Y.obj).app E.obj).app (dual P₀.obj)))
  have hg' : Statements.IsQuasiAffineHom g'.hom :=
    IsQuasiAffineHom.of_isPullback (AlgebraicSpaces.isPullback_hom B S hS sq.flip) hg
  have hP' := isCompactGeneratorQc_pullQc hpb hsuppT h0AED h09M8 hpp hA7 hZ
    Y'.property.1 Y'.property.2 Y.property.1 Y.property.2 g'.hom hg' P hP
  exact isIso_of_isIso_pushTensor hsuppT h0AED h0GFD h09M8 hPq hZ f'.hom
    (isQcqsHom f') _ hP' _
    (isIso_pushQc_map_whiskerRight_relativeDualBaseChange hassoc h0E55 sq hθ
      adjY adjY' hbraid h08IN hcomp hA hT h0A8A E P₀ hP₀ hK)

end RelativeFM.Spaces.BaseChangeAdjoints
