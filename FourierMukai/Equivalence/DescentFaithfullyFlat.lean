/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.Adjoints.Basic
public import FourierMukai.BaseChange.Adjoints.RelativeDual
public import FourierMukai.BaseChange.Adjoints.RelativeDualizingBaseChange
public import FourierMukai.BaseChange.Adjoints.RightAdjointBoundedCoherent
public import FourierMukai.CategoricalPreliminaries.Basic
public import FourierMukai.Equivalence.AdjointBaseChange
public import FourierMukai.ForMathlib.CategoryTheory.Adjunction.UnitIso
public import FourierMukai.Mates.PullPush.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback

/-!
# GL26 Proposition 10.11 (1): descent along a quasi-affine faithfully flat `t`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10.

## Main definitions

* `phiQcIso`, `phiTQcIso`, `swapPhiQcIso`, `swapPhiTQcIso`: the transforms `Φ_K`, `Φ_{L(t')^*K}`
  of a cube (`PhiQc`, `PhiTQc`) are the transforms `BaseChange.transform` of Proposition
  9.3, and the right adjoint of Proposition 9.3 is `Φ_{K'}` of the exchanged cube.
* `descentKernel`, `descentAdj`, `baseChangeDescentAdj`, `fibreTransformDqcIso`: the adjunctions
  `Φ_K ⊣ Φ_{K'}` over `S'` (independent of `t`) and `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` at a
  quasi-affine `t` (Proposition 9.3; the second from Lemma 9.2,
  `BaseChange.isIso_relativeDualBaseChange`), and the identification of
  the latter's left adjoint with `fibreTransform f₁ f₂ t K` on `D_qc`.

## Main results

* **`eq_ff_descent`** (`eq:ff_descent1`, `eq:ff_descent2`): for `t` quasi-affine (not necessarily
  flat), `Lt₁^*(η_E)` is invertible iff `η'_{Lt₁^*E}` is, and `Lt₂^*(ε_A)` iff `ε'_{Lt₂^*A}`,
  through `α^{K'}` (Lemma 6.11) and `λ^K` (Proposition 10.5).
* `descent_dqc`: if `Φ_{L(t')^*K}` is fully faithful (an equivalence) on `D_qc`, so is `Φ_K`,
  for `t` quasi-affine, flat and surjective: `eq_ff_descent` and Lemma 2.14
  (`lem:faithfully_flat_is_conservative`).
* **`descent_dbCoh_quasiAffine_faithfullyFlat`: Proposition 10.11 (1)**
  (`prop:descent`, case
  `prop:descent1`): the fully faithful case, and the equivalence case from Corollary 9.4
  (`BaseChange.dbCoh_obj_of_adjunction_transformOver`, used by name).
  Proof: Lemma 10.9 over `T` (`D^b_coh` ⇒ `D_qc`), `descent_dqc`, Lemma 10.9 over `S'`
  (`D_qc` ⇒ `D^b_coh`).

## Implementation notes

The proofs use [GL26, Proposition 3.12, (3) ⇒ (1)] (`Perfectness.perf_of_tensorPointBounded`),
Proposition 6.2 (`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), Lemma 9.2
(`BaseChange.isIso_relativeDualBaseChange`), which gives the adjunction `Φ_{L(t')^*K} ⊣
Φ_{L(t')^*K'}` through Proposition 9.3 (`BaseChange.baseChangeTransformAdjOfIsIso`), and,
for equivalences, Corollary 9.4 (`BaseChange.dbCoh_obj_of_adjunction_transformOver`).

### Formal statements

"Faithfully flat" is rendered as flat and surjective.  Part (2) (`prop:descent2_closed`, closed
points) is in `DescentClosedFibres.lean`.

## References

* [GL26] Propositions 3.12 and 10.11.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 08H4.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Equivalence

open FourierMukai.AlgebraicSpace FourierMukai.BaseChange FourierMukai.RelativelyPerfect

open FourierMukai.CategoricalPreliminaries FourierMukai.IntegralTransform FourierMukai.Mates
  FourierMukai.RelativelyQuasiPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The transforms of a cube as `BaseChange.transform` -/

section Transforms

variable {C : FMCube (AlgebraicSpaces B S hS)} (hC : PushQcqs C) {K : D B S hS C.Y₁₂} (hK : Dqc
  C.Y₁₂ K)

/-- `Φ_K` of a cube (`PhiQc`) is the transform `BaseChange.transform` along `f'₂`, `f'₁`
(componentwise the identity). -/
def phiQcIso : PhiQc hC hK ≅
    BaseChange.transform C.f'₂ C.f'₁ hC.qc_f'₁ hC.qs_f'₁ ⟨K, hK⟩ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- `Φ_{L(t')^*K}` of a cube (`PhiTQc`) is the transform along `g'₂`, `g'₁` of `L(t')^*K`. -/
def phiTQcIso : PhiTQc hC hK ≅
    BaseChange.transform C.g'₂ C.g'₁ hC.qc_g'₁ hC.qs_g'₁
      ((pullQc C.t').obj ⟨K, hK⟩) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The right adjoint of Proposition 9.3 in the order of its proof, `A ↦ R(p)_*(K' ⊗^L L(q)^*A)`,
is `Φ_{K'}` of the exchanged cube (`L(q)^*A ⊗^L K'`), through the symmetry of `⊗^L`. -/
def swapPhiQcIso (hC' : PushQcqs (swapCube C)) (K' : (Dqc C.Y₁₂).FullSubcategory) :
    pullQc C.f'₁ ⋙ tensorQc K' ⋙ pushQc C.f'₂ hC'.qc_f'₁ hC'.qs_f'₁ ≅
      PhiQc hC' K'.property :=
  Functor.isoWhiskerLeft (pullQc C.f'₁) (Functor.isoWhiskerRight (braidQc K') _) ≪≫
    (phiQcIso hC' K'.property).symm

/-- The same for the base-changed kernels: `A ↦ R(g'₂)_*(L(t')^*K' ⊗^L L(g'₁)^*A)` is
`Φ_{L(t')^*K'}` of the exchanged cube. -/
def swapPhiTQcIso (hC' : PushQcqs (swapCube C)) (K' : (Dqc C.Y₁₂).FullSubcategory) :
    pullQc C.g'₁ ⋙ tensorQc ((pullQc C.t').obj K') ⋙
        pushQc C.g'₂ hC'.qc_g'₁ hC'.qs_g'₁ ≅
      PhiTQc hC' K'.property :=
  Functor.isoWhiskerLeft (pullQc C.g'₁) (Functor.isoWhiskerRight (braidQc _) _) ≪≫
    (phiTQcIso hC' K'.property).symm

end Transforms

/-! ### Descent on `D_qc`, and Proposition 10.11 (1) -/

section Descent

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- The kernel `K' = 𝐑𝓗om(K, (f'₁)^×𝒪_{Y₂})` of the right adjoint of `Φ_K` in Proposition 9.3
(`prop:right_adjoint_pullback`), `f'₁ = pullback.snd f₁ f₂`; `𝐑𝓗om` is `qcHom` for the coherator
of Lemma 2.11 on `Y₁ ×_{S'} Y₂`. -/
def descentKernel (hY₂ : IsNoetherianSpace Y₂) (hW : IsNoetherianSpace (pullback f₁ f₂))
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) : (Dqc (pullback f₁ f₂)).FullSubcategory :=
  (qcHom (coheratorAdj _ hW.1 hW.2.1) K).obj
    ((upperTimes (ObjectProperty.homMk (pullback.snd f₁ f₂) :
        (⟨pullback f₁ f₂, isQcqs_iff.2 ⟨hW.1, hW.2.1⟩⟩ : Sp B S hS) ⟶
          ⟨Y₂, isQcqs_iff.2 ⟨hY₂.1, hY₂.2.1⟩⟩)).obj
      (IntegralTransform.structureQcObj Y₂))

/-- **The adjunction `Φ_K ⊣ Φ_{K'}` of Proposition 9.3 over `S'`** (`prop:right_adjoint_pullback`
at `t = 1`): for `K ∈ D_qc(Y₁ ×_{S'} Y₂)` quasi-perfect over `Y₂` (from Proposition 6.2 when `K`
is pseudo-coherent and relatively perfect over `Y₂`), `Φ_K` on `D_qc`
(`BaseChange.transform`, which is `transformOver f₁ f₂ K` restricted to `D_qc`:
`transformDqcIso`) is left adjoint to
`A ↦ R(f'₂)_*(K' ⊗^L L(f'₁)^*A)`, `K' = descentKernel`.  From Proposition 5.12 at `G = 𝒪`
(`BaseChange.transformAdjOfIso`).  It does not depend on a base change `t`. -/
def descentAdj (hY₂ : IsNoetherianSpace Y₂) (hW : IsNoetherianSpace (pullback f₁ f₂))
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (K : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K.obj) :
    BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_snd hf₁))
        (IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_snd hf₁)) K ⊣
      pullQc (pullback.snd f₁ f₂) ⋙
        tensorQc (descentKernel f₁ f₂ hY₂ hW K) ⋙
          pushQc (pullback.fst f₁ f₂)
            (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_fst hf₂))
            (IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_fst hf₂)) :=
  let fsp : (⟨pullback f₁ f₂, isQcqs_iff.2 ⟨hW.1, hW.2.1⟩⟩ : Sp B S hS) ⟶
      ⟨Y₂, isQcqs_iff.2 ⟨hY₂.1, hY₂.2.1⟩⟩ :=
    ObjectProperty.homMk (pullback.snd f₁ f₂)
  haveI := isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom
    fsp.hom (isQcqsHom fsp) hY₂.1
    (coheratorAdj _ hW.1 hW.2.1) (coheratorAdj Y₂ hY₂.1 hY₂.2.1) K hqp
    (IntegralTransform.structureQcObj Y₂)
  BaseChange.transformAdjOfIso (pullback.fst f₁ f₂)
    fsp.hom (hp₂ := isQcqsHom fsp) (coheratorAdj _ hW.1 hW.2.1) K
    (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_fst hf₂))
    (IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_fst hf₂))
    (fun A ↦ by rw [← tensorComparisonQcNatTrans_app]; infer_instance)
    (descentKernel f₁ f₂ hY₂ hW K)
    (Iso.refl _)

/-- **The adjunction `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` of Proposition 9.3 at `t`**
(`prop:right_adjoint_pullback`), for `t` quasi-affine: Lemma 9.2
(`BaseChange.isIso_relativeDualBaseChange`, for the square
`t' : Y₁ ×_{S'} Y₂ ×_{S'} T ⟶ Y₁ ×_{S'} Y₂` over `t₂ : Y₂ ×_{S'} T ⟶ Y₂`, whose `θ_□` is invertible
because `f₁` is flat, Lemma 7.20) and Proposition 5.12 for `L(t')^*K` (quasi-perfect over
`Y₂ ×_{S'} T`), through `BaseChange.baseChangeTransformAdjOfIsIso`.  Its left adjoint is
`fibreTransform f₁ f₂ t K` restricted to `D_qc` (`fibreTransformDqcIso`). -/
def baseChangeDescentAdj (hY₂ : IsNoetherianSpace Y₂)
    (hW : IsNoetherianSpace (pullback f₁ f₂))
    (hY₁T : IsNoetherianSpace (pullback f₁ t)) (hY₂T : IsNoetherianSpace (pullback f₂ t))
    (hWT : IsNoetherianSpace (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)))
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (hfl₁ : IsFlatHom f₁)
    (ht : AlgebraicSpace.IsQuasiAffineHom t)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) (hKdb : DbCoh _ K.obj)
    (h2 : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hqpT : IsQuasiPerfect (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
      (IntegralTransform.baseChangeKernel f₁ f₂ t K.obj)) :
    BaseChange.transform (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
        (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
        (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
        (IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
        ((pullQc (cubeMap f₁ f₂ t)).obj K) ⊣
      pullQc (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) ⋙
        tensorQc ((pullQc (cubeMap f₁ f₂ t)).obj
          (descentKernel f₁ f₂ hY₂ hW K)) ⋙
        pushQc (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_fst (isProperHom_snd hf₂)))
          (IntegralTransform.isQuasiSeparated_of_isProper
            (isProperHom_fst (isProperHom_snd hf₂))) :=
  let Ysp : Sp B S hS := ⟨pullback f₁ f₂, isQcqs_iff.2 ⟨hW.1, hW.2.1⟩⟩
  let Xsp : Sp B S hS := ⟨Y₂, isQcqs_iff.2 ⟨hY₂.1, hY₂.2.1⟩⟩
  let X'sp : Sp B S hS := ⟨pullback f₂ t, isQcqs_iff.2 ⟨hY₂T.1, hY₂T.2.1⟩⟩
  let Y'sp : Sp B S hS :=
    ⟨pullback (pullback.snd f₁ t) (pullback.snd f₂ t), isQcqs_iff.2 ⟨hWT.1, hWT.2.1⟩⟩
  let Wsp : Sp B S hS := ⟨pullback f₁ t, isQcqs_iff.2 ⟨hY₁T.1, hY₁T.2.1⟩⟩
  let fsp : Ysp ⟶ Xsp := ObjectProperty.homMk (pullback.snd f₁ f₂)
  let gsp : X'sp ⟶ Xsp := ObjectProperty.homMk (pullback.fst f₂ t)
  let f'sp : Y'sp ⟶ X'sp := ObjectProperty.homMk (pullback.snd _ _)
  let g'sp : Y'sp ⟶ Ysp := ObjectProperty.homMk (cubeMap f₁ f₂ t)
  let qsp : Y'sp ⟶ Wsp := ObjectProperty.homMk (pullback.fst _ _)
  have sq : IsPullback g'sp.hom f'sp.hom fsp.hom gsp.hom := isPullback_cubeMap_snd f₁ f₂ t
  have hfl' : IsFlatHom (pullback.snd f₁ f₂) :=
    IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ f₂) hfl₁
  have hθ := isIso_theta_of_torIndep sq
    (Mates.torIndep_iff.2 <| Space.torIndependent_of_isFlat_left fsp.hom gsp.hom hfl')
  have h92' := BaseChange.isIso_relativeDualBaseChange_of_isFlat sq
    (coheratorAdj _ hW.1 hW.2.1) (coheratorAdj _ hWT.1 hWT.2.1) hY₂ hW (isProperHom_snd hf₁)
    hfl' (AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₂ t).flip) ht) K hKdb h2
  haveI := isIso_tensorComparisonQcNatTrans_of_isQuasiPerfect_of_isQcqsHom
    f'sp.hom (isQcqsHom f'sp) hY₂T.1
    (coheratorAdj _ hWT.1 hWT.2.1) (coheratorAdj _ hY₂T.1 hY₂T.2.1)
    ((pullQc g'sp.hom).obj K) hqpT (IntegralTransform.structureQcObj X'sp.obj)
  BaseChange.baseChangeTransformAdjOfIsIso sq hθ
    (coheratorAdj _ hW.1 hW.2.1) (coheratorAdj _ hWT.1 hWT.2.1) qsp K h92'
    (fun A ↦ by rw [← tensorComparisonQcNatTrans_app]; infer_instance)

/-- The left adjoint of `baseChangeDescentAdj` is `fibreTransform f₁ f₂ t K` restricted to `D_qc`
(definitionally). -/
def fibreTransformDqcIso (hqc : IsQuasiCompact B S hS
      (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hqs : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory) :
    BaseChange.transform (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
        (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hqc hqs
        ((pullQc (cubeMap f₁ f₂ t)).obj K) ⋙ (Dqc (pullback f₂ t)).ι ≅
      (Dqc (pullback f₁ t)).ι ⋙ IntegralTransform.fibreTransform f₁ f₂ t K.obj :=
  BaseChange.transformCompιIso _ _ hqc hqs _ ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (IntegralTransform.fibreTransform_eq f₁ f₂ t K.obj).symm)

/-- **`eq:ff_descent1`, `eq:ff_descent2`** (GL26, proof of Proposition 10.11 (`prop:descent`)):
in Setup 2.20 with `t` quasi-affine (not necessarily flat), for the adjunctions
`Φ_K ⊣ Φ_{K'}` (`descentAdj`) and `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` (`baseChangeDescentAdj`) on `D_qc`:
`Lt₁^*(η_E)` is invertible iff the unit `η'_{Lt₁^*E}` is, and `Lt₂^*(ε_A)` is invertible iff the
counit `ε'_{Lt₂^*A}` is.  The arrows are identified up to the isomorphisms `α^{K'}` (Lemmas 6.11,
10.2) and `λ^K` (Proposition 10.5), by the general statement on units and counits through a mate
(`Adjunction.isIso_map_unit_counit_iff_of_mates_ofNatIso`). -/
theorem eq_ff_descent (hY₁ : IsNoetherianSpace Y₁) (hY₂ : IsNoetherianSpace Y₂)
    (hW : IsNoetherianSpace (pullback f₁ f₂)) (hY₁T : IsNoetherianSpace (pullback f₁ t))
    (hY₂T : IsNoetherianSpace (pullback f₂ t))
    (hWT : IsNoetherianSpace (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)))
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : AlgebraicSpace.IsQuasiAffineHom t) (K : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K.obj) (hKdb : DbCoh _ K.obj)
    (h2 : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hqpT : IsQuasiPerfect (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
      (IntegralTransform.baseChangeKernel f₁ f₂ t K.obj)) :
    let adj := descentAdj
      f₁ f₂ hY₂ hW hf₁ hf₂ K hqp
    let adj' := baseChangeDescentAdj
      f₁ f₂ t hY₂ hW hY₁T hY₂T hWT hf₁ hf₂ hfl₁ ht K hKdb h2
      hqpT
    (∀ E : (Dqc Y₁).FullSubcategory,
      IsIso ((pullQcP (pullback.fst f₁ t)).map (adj.unit.app E)) ↔
        IsIso (adj'.unit.app ((pullQcP (pullback.fst f₁ t)).obj E))) ∧
    (∀ A : (Dqc Y₂).FullSubcategory,
      IsIso ((pullQcP (pullback.fst f₂ t)).map (adj.counit.app A)) ↔
        IsIso (adj'.counit.app ((pullQcP (pullback.fst f₂ t)).obj A))) := by
  have hC := pushQcqs_setupCube_of_isNoetherianSpace f₁ f₂ t hY₁ hY₂ hY₁T hY₂T hf₁
  have hC' := pushQcqs_swapCube_setupCube_of_isNoetherianSpace f₁ f₂ t hY₁ hY₂ hY₁T hY₂T hf₂
  have hfl'₁ := isFlat_setupCube_f'₁ f₁ f₂ t hfl₁
  have hfl'₂ := isFlat_setupCube_f'₂ f₁ f₂ t hfl₂
  have ht'qc := (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS)
    B.contains_terminal (pullback
    f₁ f₂).2 hW.2.1 hWT.1 (cubeMap f₁ f₂ t).hom
  have ht'qs := (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S
    hS) B.contains_terminal (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)).2 hWT.2.1
    (cubeMap f₁ f₂ t).hom
  let K' := descentKernel f₁ f₂ hY₂ hW K
  intro adj₀ adj'₀
  let adj : PhiQc hC K.property ⊣ PhiQc hC' K'.property :=
    (adj₀.ofNatIsoLeft (phiQcIso hC K.property).symm).ofNatIsoRight (swapPhiQcIso hC' K')
  let adj' : PhiTQc hC K.property ⊣ PhiTQc hC' K'.property :=
    (adj'₀.ofNatIsoLeft (phiTQcIso hC K.property).symm).ofNatIsoRight (swapPhiTQcIso hC' K')
  obtain ⟨hα, -, -⟩ := isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat hC' K'.property
    hfl'₂ hfl'₁ ht'qc ht'qs
  have hlam := isIso_mateEquiv_symm_alphaQc (setupCube f₁ f₂ t) hC
      hC'
    K.property K'.property hfl'₁ hfl'₂ ht'qc ht'qs adj adj'
  exact Adjunction.isIso_map_unit_counit_iff_of_mates_ofNatIso (G := pullQcP (pullback.fst f₁ t))
    (H := pullQcP (pullback.fst f₂ t)) adj₀ (phiQcIso hC K.property).symm (swapPhiQcIso hC' K')
    adj'₀ (phiTQcIso hC K.property).symm (swapPhiTQcIso hC' K') (alphaQc hC' K'.property) hα hlam

/-- **Proposition 6.2 for a kernel**: `K ∈ D_qc(Y₁ ×_{S'} Y₂)` pseudo-coherent and relatively
perfect over `Y₂` is quasi-perfect over `Y₂` and lies in `D^b_coh`. -/
theorem isQuasiPerfect_snd_and_dbCoh_of_isRelPerfOverSnd (hY₂ : IsNoetherianSpace Y₂)
    (hf₁ : IsProperHom f₁) {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K)
    (hKpc : AlgebraicSpace.IsPseudoCoherent _ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    IsQuasiPerfect (pullback.snd f₁ f₂) K ∧ DbCoh _ K := by
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have h := FourierMukai.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh _ hY₂ hW
    (isProperHom_snd hf₁) K (BaseChange.dminusCoh_of_isPseudoCoherent hW hKq hKpc)
  exact ⟨h.1.1 h2, h.2 h2⟩

/-- In Setup 2.20 with `t` quasi-affine, for `K` pseudo-coherent and relatively perfect over `Y₂`,
the kernel `L(t')^*K` is quasi-perfect over `Y₂ ×_{S'} T` (`isRelPerfOverSnd_baseChangeKernel` and
Proposition 6.2). -/
theorem isQuasiPerfect_baseChangeKernel (hS' : IsNoetherianSpace S')
    (hT' : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (ht : AlgebraicSpace.IsQuasiAffineHom t)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    IsQuasiPerfect (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
      (IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
  (isQuasiPerfect_snd_and_dbCoh_of_isRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
    (isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT' (isProperHom_snd hf₂))
    (isProperHom_snd hf₁)
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ K hKq)
    (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ K hKpc)
    (isRelPerfOverSnd_baseChangeKernel f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ ht h2)).1

/-- **`eq:ff_descent1`, `eq:ff_descent2`** under the hypotheses of Proposition 10.11
(`prop:descent`): for `t` quasi-affine, `Lt₁^*(η_A)` is invertible for every `A ∈ D_qc(Y₁)` if
`Φ_{L(t')^*K}` is fully faithful on `D_qc`, and `Lt₂^*(ε_A)` for every `A ∈ D_qc(Y₂)` if
`Φ_{L(t')^*K}` is an equivalence on `D_qc`; `η`, `ε` are the unit and counit of `descentAdj`. -/
theorem isIso_pullQcP_map_unit_and_counit (hS' : IsNoetherianSpace S')
    (hT' : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (ht : AlgebraicSpace.IsQuasiAffineHom t)
    (K : (Dqc (pullback f₁ f₂)).FullSubcategory)
    (hKpc : AlgebraicSpace.IsPseudoCoherent _ K.obj) (h2 : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hY₂ : IsNoetherianSpace Y₂) (hW : IsNoetherianSpace (pullback f₁ f₂))
    (hqp : IsQuasiPerfect (pullback.snd f₁ f₂) K.obj) :
    let adj := descentAdj f₁ f₂ hY₂ hW hf₁ hf₂ K hqp
    (FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K.obj) →
      ∀ A, IsIso ((pullQcP (pullback.fst f₁ t)).map (adj.unit.app A))) ∧
    (IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K.obj) →
      ∀ A, IsIso ((pullQcP (pullback.fst f₂ t)).map (adj.counit.app A))) := by
  intro adj
  have hY₁T := isNoetherianSpace_of_isProperHom (pullback.snd f₁ t) hT' (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT' (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  have hKdb := (isQuasiPerfect_snd_and_dbCoh_of_isRelPerfOverSnd f₁ f₂ hY₂ hf₁ K.property hKpc
    h2).2
  have hqpT := isQuasiPerfect_baseChangeKernel f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ ht K.property hKpc h2
  have hdesc := eq_ff_descent f₁ f₂ t (isNoetherianSpace_of_isProperHom f₁ hS' hf₁) hY₂ hW
    hY₁T hY₂T hWT hf₁ hfl₁ hf₂ hfl₂ ht K hqp hKdb h2 hqpT
  let adj' := baseChangeDescentAdj f₁ f₂ t hY₂ hW hY₁T hY₂T hWT hf₁ hf₂ hfl₁ ht K hKdb h2 hqpT
  let e' := fibreTransformDqcIso f₁ f₂ t
    (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)))
    (IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁))) K
  refine ⟨fun hff A ↦ ?_, fun heq A ↦ ?_⟩
  · obtain ⟨_, _⟩ := (fullyFaithfulOn_dqc_iff e').1 hff
    have : IsIso adj'.unit := adj'.unit_isIso_of_L_fully_faithful
    exact (hdesc.1 A).2 (NatIso.isIso_app_of_isIso adj'.unit _)
  · have := (isEquivalenceOn_dqc_iff e').1 heq
    exact (hdesc.2 A).2 (adj'.isIso_counit_app_of_iso (Functor.objObjPreimageIso _ _).symm)

/-- **Lemma 2.14 on `D_qc`** (`lem:faithfully_flat_is_conservative`) for a base change
`Y ×_{S'} T ⟶ Y` of a faithfully flat `t : T ⟶ S'`: the pullback
`D_qc(Y) ⥤ D_qc(Y ×_{S'} T)` reflects isomorphisms. -/
theorem isIso_of_isIso_pullQcP_fst_map {Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')
    (htfl : IsFlatHom t) (hts : IsSurjective B S hS t.hom) {E F : (Dqc Y).FullSubcategory}
    (φ : E ⟶ F) (h : IsIso ((pullQcP (pullback.fst f t)).map φ)) : IsIso φ := by
  have h₃ : IsIso ((pull (pullback.fst f t)).map φ.hom) :=
    Functor.map_isIso (Dqc (pullback f t)).ι ((pullQcP (pullback.fst f t)).map φ)
  have : IsIso ((Dqc Y).ι.map φ) :=
    AlgebraicSpace.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective (pullback.fst f t)
      (IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f t).flip htfl)
      (isSurjective_of_isPullback B S hS (IsPullback.of_hasPullback f t).flip hts)
      φ.hom E.property F.property h₃
  exact isIso_of_reflects_iso _ (Dqc Y).ι

/-- **Descent of full faithfulness on `D_qc`** (GL26, proof of Proposition 10.11 (1)): in Setup 2.20
with `t` quasi-affine and faithfully flat, for `K ∈ D_qc` pseudo-coherent and relatively perfect
over `Y₂`, if `Φ_{L(t')^*K}` is fully faithful (resp. an equivalence) on `D_qc` so is `Φ_K`.
Proof: the unit `η'` (resp. counit `ε'`) of `baseChangeDescentAdj` is invertible, hence so is
`Lt₁^*(η_E)` (resp. `Lt₂^*(ε_A)`) by `eq_ff_descent`, hence `η_E` (resp. `ε_A`) since `Lt_i^*`
reflects isomorphisms (Lemma 2.14, `lem:faithfully_flat_is_conservative`, `t_i` faithfully flat).
`K` and `L(t')^*K` are quasi-perfect over `Y₂`, `Y₂ ×_{S'} T` by Proposition 6.2
(`BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh`), and
`L(t')^*K` is relatively perfect over `Y₂ ×_{S'} T` (`isRelPerfOverSnd_baseChangeKernel`). -/
theorem descent_dqc (hS' : IsNoetherianSpace S') (hT' : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : AlgebraicSpace.IsQuasiAffineHom t) (htfl : IsFlatHom t) (hts : IsSurjective B S hS t.hom)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    (FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K) →
      FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) ∧
    (IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K) →
      IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) := by
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have : (Dqc (pullback f₂ t)).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.isClosedUnderIsomorphisms_dqc _
  have : (Dqc Y₂).IsClosedUnderIsomorphisms := AlgebraicSpace.isClosedUnderIsomorphisms_dqc
    Y₂
  let Kq : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨K, hKq⟩
  have hqp := (isQuasiPerfect_snd_and_dbCoh_of_isRelPerfOverSnd f₁ f₂ hY₂ hf₁ hKq hKpc h2).1
  let adj := descentAdj f₁ f₂ hY₂ hW hf₁ hf₂ Kq hqp
  let e := transformDqcIso f₁ f₂
    (IntegralTransform.isQuasiCompact_of_isProper (isProperHom_snd hf₁))
    (IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_snd hf₁)) Kq
  -- `eq:ff_descent1`, `eq:ff_descent2`: `Lt₁^*(η)`, `Lt₂^*(ε)` are invertible
  have hdesc := isIso_pullQcP_map_unit_and_counit f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ hfl₂ ht Kq hKpc h2
    hY₂ hW hqp
  -- Lemma 2.14: `Lt_i^*` reflects isomorphisms of `D_qc(Y_i)`
  have hunit (hff : FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K)) :
      IsIso adj.unit := by
    have hη (E) : IsIso (adj.unit.app E) :=
      isIso_of_isIso_pullQcP_fst_map t f₁ htfl hts _ (hdesc.1 hff E)
    exact NatIso.isIso_of_isIso_app _
  refine ⟨fun hff ↦ (fullyFaithfulOn_dqc_iff e).2 ?_, fun heq ↦ (isEquivalenceOn_dqc_iff e).2 ?_⟩
  · have := hunit hff
    exact ⟨adj.fullyFaithfulLOfIsIsoUnit.full, adj.fullyFaithfulLOfIsIsoUnit.faithful⟩
  · have := hunit heq.fullyFaithfulOn
    have hε (A) : IsIso (adj.counit.app A) :=
      isIso_of_isIso_pullQcP_fst_map t f₂ htfl hts _ (hdesc.2 heq A)
    have : IsIso adj.counit := NatIso.isIso_of_isIso_app _
    exact adj.toEquivalence.isEquivalence_functor

/-- **Proposition 10.11 (1)** (`prop:descent`, `prop:descent1`), both cases: the fully faithful
case, and the equivalence case from Corollary 9.4.  Proof: Lemma 10.9 over `T` for `L(t')^*K`
(`D^b_coh` ⇒ `D_qc`, which needs no Corollary 9.4), the descent on `D_qc` (`descent_dqc`), and
Lemma 10.9 over `S'` (`D_qc` ⇒ `D^b_coh`; for equivalences this is where Corollary 9.4 enters).
`L(t')^*K` is pseudo-coherent (Stacks 08H4) and relatively perfect over each `Y_i ×_{S'} T`
(`isRelPerfOverFst_baseChangeKernel`, `isRelPerfOverSnd_baseChangeKernel`). -/
theorem descent_dbCoh_quasiAffine_faithfullyFlat_core (hS' : IsNoetherianSpace S') (hT' :
    IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : AlgebraicSpace.IsQuasiAffineHom t) (htfl : IsFlatHom t) (hts : IsSurjective B S hS t.hom)
    {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    (FullyFaithfulOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ t K) →
      FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) ∧
    (IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ t K) →
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hY₁T := isNoetherianSpace_of_isProperHom (pullback.snd f₁ t) hT' (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT' (isProperHom_snd hf₂)
  have hbase := tfae_fFOrEquivOn_dqc_dbCoh_perf_core
    f₁ f₂ hS' hY₁ hY₂ hf₁ hf₂ hKq hKpc h1 h2
  have h1T := isRelPerfOverFst_baseChangeKernel
    f₁ f₂ t hS' hT' hf₁ hf₂ hfl₂ ht h1
  have h2T := isRelPerfOverSnd_baseChangeKernel
    f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ ht h2
  have hTl := tfae_fFOrEquivOn_dqc_dbCoh_perf_core
    (pullback.snd f₁ t) (pullback.snd f₂ t) hT' hY₁T hY₂T
    (isProperHom_snd hf₁) (isProperHom_snd hf₂)
      (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ K hKq)
      (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ K hKpc) h1T h2T
  have hdesc := descent_dqc
    f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ hfl₂ ht htfl hts hKq hKpc h2
  rw [IntegralTransform.fibreTransform_eq] at hdesc ⊢
  exact ⟨fun h ↦ (hbase.1.out 1 2).1 (hdesc.1 ((hTl.1.out 1 2).2 h)),
    fun h ↦ (hbase.2.2.out 1 2).1 (hdesc.2 (hTl.2.1 h))⟩

/-- **Proposition 10.11 (1)** (`prop:descent`, case `prop:descent1`).  In Setup 2.20 (`S'`, `T`
Noetherian, `f_i` proper flat) with `t` quasi-affine and faithfully flat, let
`K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively perfect over each `Y_i`.  If
`Φ_{L(t')^*K}` is fully faithful (`equiv = false`), resp. an equivalence (`equiv = true`), on
`D^b_coh`, then so is `Φ_K`.  "Faithfully flat" is rendered as flat and surjective.  Corollary 9.4
(`BaseChange.dbCoh_obj_of_adjunction_transformOver`) is used by name, only for
"an equivalence".

Source statement: "Consider \Cref{setup:fm_cube_pullback}.  Let
$K\in D_{qc}(Y_1 \times_{S} Y_2)$ be pseudocoherent and relatively perfect over each $Y_i$.  If
$\Phi_{\mathbf{L}(t^\prime)^\ast K}$ is fully faithful (resp. an equivalence) on $D^b_{coh}$
where $t$ is one of the following: (1) $t$ is quasi-affine and faithfully flat; (2) for every
finite type representative $t\colon \operatorname{Spec}(k)\to S$ of a closed point $p\in S$;
then so is $\Phi_{K}$."  This is case (1); case (2) is `descent_dbCoh_closedFibres`. -/
@[paper GL26 "prop:descent" "(1)"]
theorem descent_dbCoh_quasiAffine_faithfullyFlat (hS' : IsNoetherianSpace S')
    (hT' : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) (ht : AlgebraicSpace.IsQuasiAffineHom t)
    (htfl : IsFlatHom t)
    (hts : IsSurjective B S hS t.hom) (K : D B S hS (pullback f₁ f₂)) (hKq : Dqc _ K)
    (hKpc : AlgebraicSpace.IsPseudoCoherent _ K) (h1 : IsRelPerfOverFst f₁ f₂ K)
    (h2 : IsRelPerfOverSnd f₁ f₂ K)
    (equiv : Bool)
    (h : FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ t K)) :
    FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) := by
  have hc := descent_dbCoh_quasiAffine_faithfullyFlat_core
    f₁ f₂ t hS' hT' hf₁ hfl₁ hf₂ hfl₂ ht htfl hts hKq hKpc h1 h2
  cases equiv
  · simp only [fFOrEquivOn_false] at h ⊢
    exact hc.1 h
  · simp only [fFOrEquivOn_true] at h ⊢
    exact hc.2 h

end Descent

end FourierMukai.Equivalence
