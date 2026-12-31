/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.InternalHomBaseChange
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.MonoidalBaseChange
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.PullbackGenerator
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.RelativeDual
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Properness.PreservesPerfect
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Pullback
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.QcBridge
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Involution
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperShriekPullbackPerfect

/-!
# The base change morphism of relative duals is an isomorphism

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §9, **Lemma
9.2** (`lem:base_change_relative_dualizing_complex`): for `f` proper and flat, `g` quasi-affine and
`E ∈ D^b_coh` perfect relative to `f`, the morphism
`θ_E : L(g')^* 𝐑𝓗om(E, f^×𝒪) ⟶ 𝐑𝓗om(L(g')^*E, (f')^×𝒪)` (`relativeDualBaseChange`) is an
isomorphism.  The categorical core is `isIso_map_of_evaluation` (`InternalHomBaseChange.lean`); this
file describes `θ_E` and the adjunctions of `dqcPullPushData` on `D_qc` in the form it requires.

## Main results

* `pullMonoidal_μ`: the tensorator of `Lg^*` (`pullMonoidal`) is the inverse of AxiomMath's
  isomorphism `Lg^*(K ⊗ L) ≅ Lg^*K ⊗ Lg^*L`.
* `homEquiv_symm_qcHomPullbackMap`: the pullback–Hom morphism
  `Lg^*𝐑𝓗om(E, G) ⟶ 𝐑𝓗om(Lg^*E, Lg^*G)` (GL26 Lemma 2.16) is
  adjoint to `Lg^*𝐑𝓗om(E, G) ⊗ Lg^*E ≅ Lg^*(𝐑𝓗om(E, G) ⊗ E) ⟶ Lg^*G`.
* `homEquiv_symm_relativeDualBaseChange`: **`θ_E` is adjoint to**
  `L(g')^*𝐑𝓗om(E, f^×𝒪) ⊗ L(g')^*E ⟶ L(g')^*f^×𝒪 ⟶ (f')^×Lg^*𝒪 ≅ (f')^×𝒪`, the property of `θ_E`
  used in GL26's diagram `diag:relative_dual_base_change_compatibility`.
* `adj_eq_pullQcPushQcAdj`, `isIso_projectionFormulaMap_dqcPullPushData`: the adjunction
  `Lf^* ⊣ Rf_*` of `dqcPullPushData` is `pullQcPushQcAdj`, so its projection maps
  `Rf_*E ⊗ K ⟶ Rf_*(E ⊗ Lf^*K)` are invertible.
* `isIso_pushQc_map_relativeDualBaseChange`: **`Rf'_*(θ_K)` is an isomorphism** for `K` with
  `Rf_*K` perfect (`isIso_map_of_mates`); `β_□` is not assumed invertible.
* `isIso_pushQc_map_whiskerRight_relativeDualBaseChange`: **`Rf'_*(θ_E ⊗ L(g')^*P₀)` is an
  isomorphism** for perfect `P₀` with `Rf_*K` perfect, `K = P₀^∨ ⊗ E`: it identifies with
  `Rf'_*(θ_K)` (`isIso_map_whiskerRight_of_isIso_map`).
* `isIso_relativeDualBaseChange_of_isFlat`: **Lemma 9.2**, the case of flat `f` of the next one.
* `isIso_relativeDualBaseChange`: Lemma 9.2 for squares with invertible `θ_□`.  The pullback
  `L(g')^*P₀` of a compact generator is one (`isCompactGeneratorQc_pullQc`), so an isomorphism is
  tested after the twist by it and `Rf'_*` (`isIso_of_isIso_pushTensor`); `Rf_*(P₀^∨ ⊗ E)` is
  perfect since `E` is quasi-perfect (`BaseChange.isQuasiPerfect_of_isRelativelyPerfect`).

## Implementation notes

The proof uses AxiomMath's `smallEtaleDerivedPullbackTensorIso_associativity`,
`smallEtaleDerivedPullbackTensorIso_braiding`, `smallEtaleDerivedPullbackTensorIso_comp`,
`smallEtaleDerivedModulePullbackCompIso_eq`, `isIso_smallEtaleProjectionFormulaMap`,
`isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect` and `qcohDerived_smallEtaleDerivedSheafHom`.

### Non-vacuity

`FourierMukaiTheory/Examples/BaseChange/RelativeDual.lean`
(`DCAG.Examples.isIso_relativeDualBaseChange_nonVacuity`): the identity square of a
quasi-compact quasi-separated space with coherators satisfies the hypotheses.

## References

* [GL26] Lemmas 2.16 and 9.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4, 08I3, 08IN, 08IR, 08JF, 08JJ,
  09M8, 0E5L, 0FPU.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space Functor.LaxMonoidal Functor.OplaxMonoidal

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace DCAG.RelativelyPerfect

open DCAG.IntegralTransform DCAG.Mates DCAG.Reflexivity
  DCAG.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The tensorator `Lg^*K ⊗ Lg^*L ⟶ Lg^*(K ⊗ L)` of the monoidal functor `Lg^*` (`pullMonoidal`) is
the inverse of AxiomMath's isomorphism `Lg^*(K ⊗ L) ≅ Lg^*K ⊗ Lg^*L` ([Stacks, Tag 07A4]). -/
theorem pullMonoidal_μ {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X) (K L : D B S hS X) :
    letI := monoidalD X; letI := monoidalD X'; letI := pullMonoidal g
    μ (pull g) K L = (AlgebraicSpace.pullTensorIso g K L).inv := by
  let := monoidalD X; let := monoidalD X'; let := pullMonoidal g
  have h := Monoidal.μ_δ (pull g) K L
  rw [pullMonoidal_δ, ← pullTensorIso_hom] at h
  exact (Iso.comp_hom_eq_id (AlgebraicSpace.pullTensorIso g K L)).1 h

/-- **The pullback–Hom morphism `Lg^*𝐑𝓗om(E, G) ⟶ 𝐑𝓗om(Lg^*E, Lg^*G)` is adjoint to the pullback of
the evaluation** (GL26 Lemma 2.16): under `- ⊗ Lg^*E ⊣ 𝐑𝓗om(Lg^*E, -)` on `D_qc(X')`,
`qcHomPullbackMap` is adjoint to
`Lg^*𝐑𝓗om(E, G) ⊗ Lg^*E ≅ Lg^*(𝐑𝓗om(E, G) ⊗ E) ⟶ Lg^*G` (the tensorator of `pullQcMonoidal`
followed by `Lg^*` of the evaluation).  From the same description on the whole derived category
(`Reflexivity.transpose_pull_map_comp`). -/
theorem homEquiv_symm_qcHomPullbackMap {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    {QX' : D B S hS X' ⥤ (Dqc X').FullSubcategory} (adjX' : (Dqc X').ι ⊣ QX')
    (E G : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X; letI := monoidalDqc X'
    letI := pullQcMonoidal g
    ((tensorQcRightQcHomAdj adjX' ((pullQc g).obj E)).homEquiv _ _).symm
        (qcHomPullbackMap g adjX adjX' E G) =
      μ (pullQc g) ((qcHom adjX E).obj G) E ≫
        (pullQc g).map ((tensorQcRightQcHomAdj adjX E).counit.app G) := by
  let := monoidalDqc X; let := monoidalDqc X'
  let := pullQcMonoidal g
  let ε : ((qcHom adjX E).obj G).obj ⟶ sheafHomObj E.obj G.obj :=
    adjX.counit.app (sheafHomObj E.obj G.obj)
  let ρ : (pull g).obj (sheafHomObj E.obj G.obj) ⟶
      sheafHomObj ((pullQc g).obj E).obj ((pullQc g).obj G).obj :=
    sheafHomPullbackMap g E.obj G.obj
  let q : ((pullQc g).obj ((qcHom adjX E).obj G)).obj ⟶
      sheafHomObj ((pullQc g).obj E).obj ((pullQc g).obj G).obj := (pull g).map ε ≫ ρ
  have h₂ : (Dqc X').ι.map (qcHomPullbackMap g adjX adjX' E G) ≫
      adjX'.counit.app (sheafHomObj ((pullQc g).obj E).obj ((pullQc g).obj G).obj) = q :=
    qcHomPullbackMap_comp_counit g adjX adjX' E G
  have h₁ : ((tensor X').map ((pull g).map ε ≫ sheafHomPullbackMap g E.obj G.obj)).app
      ((pull g).obj E.obj) ≫ evalMap ((pull g).obj E.obj) ((pull g).obj G.obj) =
      (AlgebraicSpace.pullTensorIso g ((qcHom adjX E).obj G).obj E.obj).inv ≫
        (pull g).map (((tensor X).map ε).app E.obj ≫ evalMap E.obj G.obj) := by
    rw [← homEquiv_symm_eq, ← homEquiv_symm_eq, ← transpose_eq_homEquiv_symm,
      ← transpose_eq_homEquiv_symm, transpose_pull_map_comp]
  have h₃ : (μ (pullQc g) ((qcHom adjX E).obj G) E).hom =
      (AlgebraicSpace.pullTensorIso g ((qcHom adjX E).obj G).obj E.obj).inv :=
    pullMonoidal_μ g _ _
  apply (Dqc X').ι.map_injective
  rw [ι_map_homEquiv_symm, h₂, homEquiv_symm_eq]
  exact (h₁.trans (congrArg₂ (· ≫ ·) h₃.symm
    (congrArg (pull g).map (ι_map_counit_tensorQcRightQcHomAdj adjX E G).symm)))

variable {Y X X' Y' : Sp B S hS} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (sq : IsPullback g'.hom f'.hom f.hom g.hom)
  (hθ : IsIso (dqcPullPushData.theta (commSq_of_isPullback sq)))
  {QY : D B S hS Y.obj ⥤ (Dqc Y.obj).FullSubcategory} (adjY : (Dqc Y.obj).ι ⊣ QY)
  {QY' : D B S hS Y'.obj ⥤ (Dqc Y'.obj).FullSubcategory} (adjY' : (Dqc Y'.obj).ι ⊣ QY')

/-- **The base change morphism `θ_E` of relative duals is adjoint to the pulled-back evaluation
followed by `β_{f,g}(𝒪_S)`**: under `- ⊗ L(g')^*E ⊣ 𝐑𝓗om(L(g')^*E, -)` on `D_qc(Y')`,
`relativeDualBaseChange … E` is adjoint to
`L(g')^*𝐑𝓗om(E, f^×𝒪) ⊗ L(g')^*E ≅ L(g')^*(𝐑𝓗om(E, f^×𝒪) ⊗ E) ⟶ L(g')^*f^×𝒪 ⟶ (f')^×Lg^*𝒪 ≅
(f')^×𝒪`. -/
theorem homEquiv_symm_relativeDualBaseChange (E : (Dqc Y.obj).FullSubcategory) :
    letI := monoidalDqc Y.obj; letI := monoidalDqc Y'.obj
    letI := pullQcMonoidal g'.hom
    ((tensorQcRightQcHomAdj adjY' ((pullQc g'.hom).obj E)).homEquiv _ _).symm
        (relativeDualBaseChange sq hθ adjY adjY' E) =
      μ (pullQc g'.hom)
          ((qcHom adjY E).obj ((upperTimes f).obj (structureQcObj X.obj))) E ≫
        (pullQc g'.hom).map ((tensorQcRightQcHomAdj adjY E).counit.app
          ((upperTimes f).obj (structureQcObj X.obj))) ≫
        (upperTimesBeta sq hθ).app (structureQcObj X.obj) ≫
        (upperTimes f').map (pullStructureQcIso g.hom).hom := by
  let := monoidalDqc Y.obj; let := monoidalDqc Y'.obj
  let := pullQcMonoidal g'.hom
  rw [relativeDualBaseChange_eq, betaStructure_eq, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_qcHomPullbackMap]
  exact Category.assoc _ _ _

/-- `θ_E ⊗ L(g')^*E` followed by the evaluation at `(f')^×𝒪` is the tensorator of `L(g')^*`, the
pulled-back evaluation and `β_{f,g}(𝒪_S)` (`homEquiv_symm_relativeDualBaseChange`). -/
theorem relativeDualBaseChange_whiskerRight_comp_counit (E : (Dqc Y.obj).FullSubcategory) :
    letI := monoidalDqc Y.obj; letI := monoidalDqc Y'.obj
    letI := pullQcMonoidal g'.hom
    relativeDualBaseChange sq hθ adjY adjY' E ▷ (pullQc g'.hom).obj E ≫
        (tensorQcRightQcHomAdj adjY' ((pullQc g'.hom).obj E)).counit.app _ =
      μ (pullQc g'.hom)
          ((qcHom adjY E).obj ((upperTimes f).obj (structureQcObj X.obj))) E ≫
        (pullQc g'.hom).map ((tensorQcRightQcHomAdj adjY E).counit.app
          ((upperTimes f).obj (structureQcObj X.obj))) ≫
        (upperTimesBeta sq hθ).app (structureQcObj X.obj) ≫
        (upperTimes f').map (pullStructureQcIso g.hom).hom :=
  (Adjunction.homEquiv_counit _ _ _ _).symm.trans
    (homEquiv_symm_relativeDualBaseChange sq hθ adjY adjY' E)

/-- The adjunction `Lf^* ⊣ Rf_*` of `dqcPullPushData` on `D_qc` is `pullQcPushQcAdj` (both have the
counit of `D(𝒪)`). -/
theorem adj_eq_pullQcPushQcAdj {Y X : Sp B S hS} (f : Y ⟶ X) :
    (dqcPullPushData.adj f : pullQc f.hom ⊣
      pushQc f.hom (isQcqsHom f).qc (isQcqsHom f).qs) =
      RelativelyQuasiPerfect.pullQcPushQcAdj f.hom (isQcqsHom f).qc (isQcqsHom f).qs := by
  apply Adjunction.ext_counit
  ext M
  exact (RelativelyQuasiPerfect.pullQcPushQcAdj_counit_app_hom f.hom _ _ M).symm

/-- **The projection maps `Rk_*K ⊗ Z ⟶ Rk_*(K ⊗ Lk^*Z)` on `D_qc`** (`dqcPullPushData`) are
invertible (`RelativelyQuasiPerfect.isIso_projectionMapRight`; the adjunction `Lk^* ⊣ Rk_*` is
`pullQcPushQcAdj`, `adj_eq_pullQcPushQcAdj`). -/
theorem isIso_projectionFormulaMap_dqcPullPushData {T U : Sp B S hS} (k : T ⟶ U)
    (K : (Dqc T.obj).FullSubcategory) (Z : (Dqc U.obj).FullSubcategory) :
    letI := monoidalDqc T.obj; letI := monoidalDqc U.obj
    letI := pullQcMonoidal k.hom
    IsIso (MonoidalProjectionFormula.projectionFormulaMap (F := pullQc k.hom)
      (G := pushQc k.hom (isQcqsHom k).qc (isQcqsHom k).qs)
      (dqcPullPushData.adj k) K Z) := by
  let := monoidalDqc T.obj; let := monoidalDqc U.obj
  let := (symmetricDqc T.obj).toBraidedCategory
  let := (symmetricDqc U.obj).toBraidedCategory
  let := pullQcBraided k.hom
  have : ∀ (I : (Dqc T.obj).FullSubcategory) (L : (Dqc U.obj).FullSubcategory),
      IsIso (projectionMapRight (RelativelyQuasiPerfect.pullQcPushQcAdj k.hom
        (isQcqsHom k).qc (isQcqsHom k).qs) I L) :=
    isIso_projectionMapRight k.hom _ _
  rw [adj_eq_pullQcPushQcAdj]
  exact RelativelyQuasiPerfect.isIso_projectionFormulaMap _ K Z

/-- **GL26 Lemma 9.2, `R f'_*(θ_K)` is an isomorphism**
(`lem:base_change_relative_dualizing_complex`, the step of the proof through diagram
  `diag:relative_dual_base_change_compatibility`): for
`K ∈ D_qc(Y)` with `Rf_*K` perfect, `Rf'_*(θ_K)` is an isomorphism, where
`θ_K : L(g')^*𝐑𝓗om(K, f^×𝒪) ⟶ 𝐑𝓗om(L(g')^*K, (f')^×𝒪)` (`relativeDualBaseChange`).

The proof is `isIso_map_of_mates`: the perfect object `Rf_*K` has a dual, and the projection maps
are invertible.

`β_□` is not assumed invertible. -/
theorem isIso_pushQc_map_relativeDualBaseChange (K : (Dqc Y.obj).FullSubcategory)
    (hK : Perf X.obj ((pushQc f.hom (isQcqsHom f).qc (isQcqsHom f).qs).obj K).obj) :
    IsIso ((pushQc f'.hom (isQcqsHom f').qc (isQcqsHom f').qs).map
      (relativeDualBaseChange sq hθ adjY adjY' K)) := by
  let := monoidalDqc X.obj; let := monoidalDqc Y.obj
  let := monoidalDqc X'.obj; let := monoidalDqc Y'.obj
  let := (symmetricDqc X.obj).toBraidedCategory
  let := (symmetricDqc Y.obj).toBraidedCategory
  let := (symmetricDqc X'.obj).toBraidedCategory
  let := (symmetricDqc Y'.obj).toBraidedCategory
  let := pullQcBraided f.hom
  let := pullQcBraided f'.hom
  let := pullQcMonoidal g.hom
  let := pullQcMonoidal g'.hom
  let _ : ExactPairing ((pushQc f.hom (isQcqsHom f).qc (isQcqsHom f).qs).obj K)
      (Mates.dualQc _ hK) :=
    Mates.exactPairingDqc _ hK
  have := isIso_projectionFormulaMap_dqcPullPushData f
  have := isIso_projectionFormulaMap_dqcPullPushData f'
  have := isMonoidal_lam_qc (commSq_of_isPullback sq)
  exact isIso_map_of_mates (F := pullQc f.hom)
    (G := pushQc f.hom (isQcqsHom f).qc (isQcqsHom f).qs)
    (dqcPullPushData.adj f) (upperTimesAdj f)
    (F' := pullQc f'.hom) (G' := pushQc f'.hom (isQcqsHom f').qc (isQcqsHom f').qs)
    (dqcPullPushData.adj f') (upperTimesAdj f')
    (u := pullQc g.hom) (v := pullQc g'.hom)
    (dqcPullPushData.lam (commSq_of_isPullback sq)).hom hθ (pullStructureQcIso g.hom)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj adjY K)
      ((upperTimes f).obj (structureQcObj X.obj)))
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj adjY' ((pullQc g'.hom).obj K))
      ((upperTimes f').obj (structureQcObj X'.obj)))
    (relativeDualBaseChange sq hθ adjY adjY' K)
    (relativeDualBaseChange_whiskerRight_comp_counit sq hθ adjY adjY' K)
    (Mates.dualQc _ hK)

/-- **GL26 Lemma 9.2, the twisted statement** (`lem:base_change_relative_dualizing_complex`): for a
perfect `P₀ ∈ D_qc(Y)` such that `Rf_*K` is perfect, `K = P₀^∨ ⊗ E`, `Rf'_*(θ_E ⊗ L(g')^*P₀)` is an
isomorphism.  GL26: as `P₀` is dualizable, `𝐑𝓗om(E, f^×𝒪) ⊗ P₀ ≅ 𝐑𝓗om(K, f^×𝒪)`, and similarly on
`Y'` for `L(g')^*P₀`; under these isomorphisms `θ_E ⊗ L(g')^*P₀` identifies with `θ_K`
(`isIso_map_whiskerRight_of_isIso_map`), and `Rf'_*(θ_K)` is an isomorphism
(`isIso_pushQc_map_relativeDualBaseChange`). -/
theorem isIso_pushQc_map_whiskerRight_relativeDualBaseChange (E : (Dqc Y.obj).FullSubcategory)
    (P₀ : (Dqc Y.obj).FullSubcategory) (hP₀ : Perf Y.obj P₀.obj)
    (hK : Perf X.obj ((pushQc f.hom (isQcqsHom f).qc (isQcqsHom f).qs).obj
      ((tensorQc (dualQc P₀ hP₀)).obj E)).obj) :
    letI := monoidalDqc Y'.obj
    IsIso ((pushQc f'.hom (isQcqsHom f').qc (isQcqsHom f').qs).map
      (relativeDualBaseChange sq hθ adjY adjY' E ▷
        (pullQc g'.hom).obj P₀)) := by
  let := monoidalDqc X.obj; let := monoidalDqc Y.obj
  let := monoidalDqc X'.obj; let := monoidalDqc Y'.obj
  let := (symmetricDqc X.obj).toBraidedCategory
  let := (symmetricDqc Y.obj).toBraidedCategory
  let := (symmetricDqc X'.obj).toBraidedCategory
  let := (symmetricDqc Y'.obj).toBraidedCategory
  let := pullQcBraided f.hom
  let := pullQcBraided f'.hom
  let := pullQcMonoidal g.hom
  let := pullQcMonoidal g'.hom
  let := Mates.exactPairingDqc P₀ hP₀
  let _ : ExactPairing (dualQc P₀ hP₀) P₀ := BraidedCategory.exactPairing_swap _ _
  exact isIso_map_whiskerRight_of_isIso_map (pullQc g'.hom)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj adjY E)
      ((upperTimes f).obj (structureQcObj X.obj)))
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj adjY' ((pullQc g'.hom).obj E))
      ((upperTimes f').obj (structureQcObj X'.obj)))
    (relativeDualBaseChange sq hθ adjY adjY' E) _
    (relativeDualBaseChange_whiskerRight_comp_counit sq hθ adjY adjY' E)
    (dualQc P₀ hP₀) P₀
    (bijective_whiskerRight_comp_counit
      (tensorQcRightQcHomAdj adjY ((tensorQc (dualQc P₀ hP₀)).obj E)) _)
    (bijective_whiskerRight_comp_counit (tensorQcRightQcHomAdj adjY'
      ((pullQc g'.hom).obj ((tensorQc (dualQc P₀ hP₀)).obj E))) _)
    (relativeDualBaseChange sq hθ adjY adjY'
      ((tensorQc (dualQc P₀ hP₀)).obj E))
    (relativeDualBaseChange_whiskerRight_comp_counit sq hθ adjY adjY' _)
    (pushQc f'.hom (isQcqsHom f').qc (isQcqsHom f').qs)
    (isIso_pushQc_map_relativeDualBaseChange sq hθ adjY adjY'
      ((tensorQc (dualQc P₀ hP₀)).obj E) hK)

/-- **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`) for squares with invertible base
change map.  Let `g' ≫ f = f' ≫ g` be a fibered square of algebraic spaces with `X`, `Y` Noetherian,
`f` proper, `g` quasi-affine and invertible base change map `θ_□`, and `E ∈ D^b_coh(Y)` `f`-perfect.
Then the morphism `θ_E : L(g')^*𝐑𝓗om(E, f^×𝒪_X) ⟶ 𝐑𝓗om(L(g')^*E, (f')^×𝒪_{X'})`
(`relativeDualBaseChange`) is an isomorphism, for every pair of coherators.  The printed statement,
for flat `f`, is `isIso_relativeDualBaseChange_of_isFlat`.

The proof twists `θ_E` by the pullback of a compact generator `P₀` of `D_qc(Y)`, which generates
`D_qc(Y')` since `g'` is quasi-affine, and applies `Rf'_*`; the result is invertible by
`isIso_pushQc_map_whiskerRight_relativeDualBaseChange`, as `Rf_*(P₀^∨ ⊗ E)` is perfect.

`β_□` is not assumed invertible. -/
@[paper GL26 "lem:base_change_relative_dualizing_complex" "for squares with invertible θ"]
theorem isIso_relativeDualBaseChange (hX : AlgebraicSpace.IsNoetherianSpace X.obj)
    (hY : AlgebraicSpace.IsNoetherianSpace Y.obj) (hfp : AlgebraicSpace.IsProperHom f.hom)
    (hg : AlgebraicSpace.IsQuasiAffineHom g.hom) (E : (Dqc Y.obj).FullSubcategory)
    (hE : DbCoh Y.obj E.obj) (hrel : RelativelyPerfect.IsRelativelyPerfect f.hom E.obj) :
    IsIso (relativeDualBaseChange sq hθ adjY adjY' E) := by
  obtain ⟨P, hP⟩ := RelativelyQuasiPerfect.exists_isCompactGeneratorQc Y.obj
    Y.property.1 Y.property.2
  let P₀ : (Dqc Y.obj).FullSubcategory := P
  have hP₀ : Perf Y.obj P₀.obj := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y.obj
    Y.property.1 Y.property.2 P).1 hP.1
  have hqp : IsQuasiPerfect f.hom E.obj := isQuasiPerfect_of_isRelativelyPerfect
      f.hom hX hY hfp hE.2 hrel
  have hK : Perf X.obj ((pushQc f.hom (isQcqsHom f).qc (isQcqsHom f).qs).obj
      ((tensorQc (dualQc P₀ hP₀)).obj E)).obj :=
    RingedSite.IsPerfect.of_iso _ (hqp.2 _ (perf_dual hP₀))
      ((push f.hom).mapIso (((tensorBraiding Y.obj).app E.obj).app (dual P₀.obj)))
  have hg' : AlgebraicSpace.IsQuasiAffineHom g'.hom :=
    AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS sq.flip)
      hg
  have hP' := isCompactGeneratorQc_pullQc
    Y'.property.1 Y'.property.2 Y.property.1 Y.property.2 g'.hom hg' P hP
  exact isIso_of_isIso_pushTensor f'.hom
    (isQcqsHom f') _ hP' _
    (isIso_pushQc_map_whiskerRight_relativeDualBaseChange sq hθ
      adjY adjY' E P₀ hP₀ hK)

/-- **Lemma 9.2** (`lem:base_change_relative_dualizing_complex`).  Let `g' ≫ f = f' ≫ g` be a
fibered square of algebraic spaces with `X`, `Y` Noetherian, `f` proper and flat and `g`
quasi-affine, and let `E ∈ D^b_coh(Y)` be `f`-perfect.  Then the morphism
`θ_E : L(g')^*𝐑𝓗om(E, f^×𝒪_X) ⟶ 𝐑𝓗om(L(g')^*E, (f')^×𝒪_{X'})` (`relativeDualBaseChange`) is an
isomorphism, for every pair of coherators.

Source statement: "Consider a fibered square of Noetherian algebraic spaces [`g' : X' → X`,
`f' : X' → S'`, `f : X → S`, `g : S' → S`] where `f` is proper and flat.  If `g` is quasi-affine
and `E ∈ D^b_coh(X)` is `f`-perfect, then the canonical morphism
$\theta_E\colon \mathbf{L}(g^\prime)^\ast \mathbf{R}\mathcal{H}\mathit{om}(E,f^!\mathcal{O}_S) \to
\mathbf{R}\mathcal{H}\mathit{om}(\mathbf{L}(g^\prime)^\ast E,
\mathbf{L}(g^\prime)^\ast f^!\mathcal{O}_S)
\xrightarrow{\mathbf{R}\mathcal{H}\mathit{om}(1,\beta_{f,g}(\mathcal{O}_S))}
\mathbf{R}\mathcal{H}\mathit{om}(\mathbf{L}(g^\prime)^\ast E, (f^\prime)^!\mathcal{O}_{S^\prime})$
is an isomorphism, where `β_{f,g}(𝒪_S)` is the morphism of Lemma 9.1."  The spaces are
named as in this file (GL26: `X ⟶ S`, `S' ⟶ S`); `f^! = f^×` (Lemma 2.22); `X'`, `Y'` Noetherian is
not needed.

The base change map `θ_□` is invertible by flat base change (Stacks 08IR, through Tor independence,
`Space.torIndependent_of_isFlat_left`), and `isIso_relativeDualBaseChange` applies. -/
@[paper GL26 "lem:base_change_relative_dualizing_complex"]
theorem isIso_relativeDualBaseChange_of_isFlat (hX : AlgebraicSpace.IsNoetherianSpace X.obj)
    (hY : AlgebraicSpace.IsNoetherianSpace Y.obj) (hfp : AlgebraicSpace.IsProperHom f.hom)
    (hfl : AlgebraicSpace.IsFlatHom f.hom) (hg : AlgebraicSpace.IsQuasiAffineHom g.hom)
    (E : (Dqc Y.obj).FullSubcategory) (hE : DbCoh Y.obj E.obj)
    (hrel : RelativelyPerfect.IsRelativelyPerfect f.hom E.obj) :
    IsIso (relativeDualBaseChange sq
      (isIso_theta_of_torIndep sq
        (torIndep_iff.2 (Space.torIndependent_of_isFlat_left f.hom g.hom hfl)))
      adjY adjY' E) :=
  isIso_relativeDualBaseChange sq _ adjY adjY' hX hY hfp hg E hE hrel

end DCAG.BaseChange
