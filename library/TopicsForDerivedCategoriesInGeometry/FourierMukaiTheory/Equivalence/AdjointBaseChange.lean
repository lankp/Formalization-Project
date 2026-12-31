/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.NonVacuity
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.QuasiAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import Preliminaries.Categories.Adjunction.Mates
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Basic
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.MonoidalPseudofunctor
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.QuasiAffineBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.MorphismOfAdjoints
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Ascent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Induced
public import TriangulatedCategories.Basic

/-!
# Base change of adjoint integral transforms, and ascent of equivalences

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10.

The *cube setup* of the docstrings below (`BaseChange.IsFMCubeSetup`, Setup 2.20): `t : T ⟶ S'` is a
morphism of Noetherian algebraic spaces, `f_i : Y_i ⟶ S'` are proper and flat, and the cube consists
of `Y₁ ×_{S'} Y₂`, the base changes of `Y₁`, `Y₂`, `Y₁ ×_{S'} Y₂` along `t`, and their projections
`t₁`, `t₂`, `t'`.

## Main definitions

* `setupCube f₁ f₂ t`: the cube of `f₁`, `f₂` and `t` built from the fibre
  products of `TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Notions.lean`, as an
  `FMCube`; its `Φ` and `ΦT` are definitionally
  `transformOver f₁ f₂ K` and `fibreTransform f₁ f₂ t K`.  `swapCube C`: the cube with `Y₁`, `Y₂`
  exchanged (same `Y₁ ×_S Y₂`), in which a kernel `K'` on `Y₁ ×_S Y₂` gives
  `Φ_{K'} : D(Y₂) ⥤ D(Y₁)`.
* `phiQcIso`, `phiTQcIso`: the transforms `Φ_K`, `Φ_{L(t')^*K}` of a cube (`PhiQc`, `PhiTQc`) are
  the transforms `BaseChange.transform` of the two spans; `swapPhiTQcCompιIso`: the second one for
  the exchanged cube, on `D(𝒪)`.
* `fibreTransformDqcIso`: the transform on `D_qc` with kernel `L(t')^*K` is the restriction of
  `fibreTransform f₁ f₂ t K`.

## Main results

* `pushQcqs_setupCube`, `pushQcqs_swapCube_setupCube`, `isFlat_setupCube_f'₁`,
  `isFlat_setupCube_f'₂`, `isQuasiCompact_setupCube_t'`, `isQuasiSeparated_setupCube_t'`: in
  the cube setup, the cube `setupCube f₁ f₂ t` has the properties that the base change morphisms
  `α^K`, `β^K` need: the base changes `f'_i`, `g'_i` of the `f_i` are proper (so quasi-compact and
  quasi-separated) and flat, and `t_i`, `t'` are quasi-compact and quasi-separated, their sources
  being Noetherian (proper over a Noetherian space) and their targets quasi-separated.
* **`isIso_mateEquiv_symm_alphaQc`: Proposition 10.5**
  (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`), for every pair of adjunctions
  `Φ_K ⊣ Φ_{K'}`, `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` on `D_qc`: the
  left mate `λ^K` of `α^{K'} : L t₁^* Φ_{K'} ⟶ Φ_{L(t')^*K'} L t₂^*` is an isomorphism, because
  `β^{K'}`, its other mate, is (`isIso_mateEquiv_symm_of_isIso`).
* `mateUnitCounitSquares_alphaQc`: **Remark 10.7** (`rem:ff_descent`), the unit and counit squares
  of `α^{K'}` and `λ^K` commute.
* `fullyFaithfulOn_and_isEquivalenceOn_dqc_fibreTransform_of_isQuasiAffineHom`: if `Φ_K` is fully
  faithful (an equivalence) on `D_qc`, so is `Φ_{L(t')^*K}`.
* **`ascent_dbCoh_quasiAffine`: Proposition 10.12** (`prop:ascending`): the same on `D^b_coh`, for
  `t` quasi-affine and `K` pseudo-coherent and relatively perfect over both factors.  One passes
  from `D^b_coh` to `D_qc` and back by `tfae_fFOrEquivOn_dqc_dbCoh_perf`.

## Implementation notes

Proposition 10.5 is proved for all `K, K' ∈ D_qc` and every pair of adjunctions; the statement as
printed is `isIso_leftMate_alphaQc_rightAdjointKernel`
(`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Equivalence/Cube.lean`).

### Non-vacuity

The hypotheses on the cube and on `K` are satisfied by identity morphisms and the zero kernel
(`DCAG.Examples.nonVacuity_fibreTransform_preserves_dbCoh_and_perf`); `PushQcqs` holds for
the identity cube (`BaseChange.pushQcqs_constFMCube`).

## References

* [GL26] Propositions 10.5 and 10.12, Remark 10.7, Lemma 3.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03KR, 073B, 07RB, 08H4.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Equivalence

open DCAG.AlgebraicSpace DCAG.BaseChange

open DCAG.CategoricalPreliminaries DCAG.IntegralTransform
  DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The cube of two morphisms and a base change -/

section Cube

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **The cube of Setup 2.20** (`setup:fm_cube_pullback`) as an `FMCube`: the fibre products of
`TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Notions.lean` (`Y_i ×_{S'} T =
pullback f_i t`, `t_i = pullback.fst f_i t`,
`g_i = pullback.snd f_i t`, `t' = cubeMap f₁ f₂ t`), with the faces over `Y₁`, `Y₂` cartesian
(`isPullback_cubeMap_fst`, `isPullback_cubeMap_snd`). -/
abbrev setupCube : FMCube (AlgebraicSpaces B S hS) where
  S₀ := S'
  T := T
  Y₁ := Y₁
  Y₂ := Y₂
  Y₁₂ := pullback f₁ f₂
  Y₁T := pullback f₁ t
  Y₂T := pullback f₂ t
  Y₁₂T := pullback (pullback.snd f₁ t) (pullback.snd f₂ t)
  t := t
  f₁ := f₁
  f₂ := f₂
  f'₁ := pullback.snd f₁ f₂
  f'₂ := pullback.fst f₁ f₂
  t₁ := pullback.fst f₁ t
  t₂ := pullback.fst f₂ t
  t' := cubeMap f₁ f₂ t
  g₁ := pullback.snd f₁ t
  g₂ := pullback.snd f₂ t
  g'₁ := pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)
  g'₂ := pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)
  isPullback_Y₁₂ := IsPullback.of_hasPullback f₁ f₂
  isPullback_Y₁T := IsPullback.of_hasPullback f₁ t
  isPullback_Y₂T := IsPullback.of_hasPullback f₂ t
  isPullback₁ := isPullback_cubeMap_fst f₁ f₂ t
  isPullback₂ := isPullback_cubeMap_snd f₁ f₂ t
  comm_T := pullback.condition

end Cube

/-- **The cube with `Y₁` and `Y₂` exchanged**: same base `S₀`, same `T`, same `Y₁ ×_S Y₂` and
`Y₁ ×_S Y₂ ×_S T`; the projections and the faces are exchanged.  For a kernel `K'` on
`Y₁ ×_S Y₂`, `(swapCube C).Φ P K'` is `Φ_{K'} : D(Y₂) ⥤ D(Y₁)`, the direction of the right adjoint
of `Φ_K` (Proposition 9.3). -/
def swapCube {C₀ : Type*} [Category C₀] (C : FMCube C₀) : FMCube C₀ where
  S₀ := C.S₀
  T := C.T
  Y₁ := C.Y₂
  Y₂ := C.Y₁
  Y₁₂ := C.Y₁₂
  Y₁T := C.Y₂T
  Y₂T := C.Y₁T
  Y₁₂T := C.Y₁₂T
  t := C.t
  f₁ := C.f₂
  f₂ := C.f₁
  f'₁ := C.f'₂
  f'₂ := C.f'₁
  t₁ := C.t₂
  t₂ := C.t₁
  t' := C.t'
  g₁ := C.g₂
  g₂ := C.g₁
  g'₁ := C.g'₂
  g'₂ := C.g'₁
  isPullback_Y₁₂ := C.isPullback_Y₁₂.flip
  isPullback_Y₁T := C.isPullback_Y₂T
  isPullback_Y₂T := C.isPullback_Y₁T
  isPullback₁ := C.isPullback₂
  isPullback₂ := C.isPullback₁
  comm_T := C.comm_T.symm

/-! ### The transforms of a cube as `BaseChange.transform` -/

section Transforms

variable {C : FMCube (AlgebraicSpaces B S hS)} (hC : PushQcqs C) {K : D B S hS C.Y₁₂}
  (hK : Dqc C.Y₁₂ K)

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

/-- `Φ_{L(t')^*K'}` of the exchanged cube is the restriction to `D_qc` of the transform along `g'₁`,
`g'₂` with kernel `L(t')^*K'`. -/
def swapPhiTQcCompιIso (hC' : PushQcqs (swapCube C)) {K' : D B S hS C.Y₁₂} (hK' : Dqc C.Y₁₂ K') :
    PhiTQc hC' hK' ⋙ (Dqc C.Y₁T).ι ≅
      (Dqc C.Y₂T).ι ⋙ spanTransform C.g'₁ C.g'₂ ((pull C.t').obj K') :=
  Functor.isoWhiskerRight (phiTQcIso hC' hK') _ ≪≫ BaseChange.transformCompιIso _ _ _ _ _

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- The transform on `D_qc` with kernel `L(t')^*K` is the restriction of `fibreTransform f₁ f₂ t K`;
it is the left adjoint of `baseChangeDescentAdj`. -/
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

end Transforms

/-! ### The cube of proper flat morphisms of Noetherian spaces -/

section Hypotheses

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- The pushforwards along `f'₁`, `g'₁`, `t₁`, `t₂` of `setupCube f₁ f₂ t` are taken along
quasi-compact quasi-separated morphisms when `Y_i` and `Y_i ×_{S'} T` are Noetherian: `f'₁`, `g'₁`
are base changes of the proper `f₁`, and `t_i` is quasi-compact and quasi-separated. -/
theorem pushQcqs_setupCube_of_isNoetherianSpace (hY₁ : IsNoetherianSpace Y₁)
    (hY₂ : IsNoetherianSpace Y₂) (hY₁T : IsNoetherianSpace (pullback f₁ t))
    (hY₂T : IsNoetherianSpace (pullback f₂ t)) (hf₁ : IsProperHom f₁) :
    PushQcqs (setupCube f₁ f₂ t) :=
  ⟨IntegralTransform.isQuasiCompact_of_isProper (isProperHom_snd hf₁),
    IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_snd hf₁),
    IntegralTransform.isQuasiCompact_of_isProper (isProperHom_snd (isProperHom_snd hf₁)),
    IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_snd (isProperHom_snd hf₁)),
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) Y₁.2
      hY₁.2.1 hY₁T.1 _,
      (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS)
      (pullback f₁ t).2 hY₁T.2.1 _,
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) Y₂.2
      hY₂.2.1 hY₂T.1 _,
      (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS)
      (pullback f₂ t).2 hY₂T.2.1 _⟩

/-- `pushQcqs_setupCube_of_isNoetherianSpace` for the cube with `Y₁` and `Y₂` exchanged. -/
theorem pushQcqs_swapCube_setupCube_of_isNoetherianSpace (hY₁ : IsNoetherianSpace Y₁)
    (hY₂ : IsNoetherianSpace Y₂) (hY₁T : IsNoetherianSpace (pullback f₁ t))
    (hY₂T : IsNoetherianSpace (pullback f₂ t)) (hf₂ : IsProperHom f₂) :
    PushQcqs (swapCube (setupCube f₁ f₂ t)) :=
  ⟨IntegralTransform.isQuasiCompact_of_isProper (isProperHom_fst hf₂),
    IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_fst hf₂),
    IntegralTransform.isQuasiCompact_of_isProper (isProperHom_fst (isProperHom_snd hf₂)),
    IntegralTransform.isQuasiSeparated_of_isProper (isProperHom_fst (isProperHom_snd hf₂)),
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) Y₂.2
      hY₂.2.1 hY₂T.1 _,
      (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS)
      (pullback f₂ t).2 hY₂T.2.1 _,
    (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS) Y₁.2
      hY₁.2.1 hY₁T.1 _,
      (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS)
      (pullback f₁ t).2 hY₁T.2.1 _⟩

/-- In the cube setup, the pushforwards along `f'₁`, `g'₁`, `t₁`, `t₂` of
`setupCube f₁ f₂ t` are taken along quasi-compact quasi-separated morphisms: `f'₁`, `g'₁` are base
changes of the proper `f₁`, and `Y_i ×_{S'} T` is Noetherian (proper over `T`), so `t_i` is
quasi-compact and quasi-separated. -/
theorem pushQcqs_setupCube (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) : PushQcqs (setupCube f₁ f₂ t) :=
  pushQcqs_setupCube_of_isNoetherianSpace f₁ f₂ t
    (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (isNoetherianSpace_of_isProperHom f₂ hS' hf₂)
    (isNoetherianSpace_of_isProperHom (pullback.snd f₁ t) hT (isProperHom_snd hf₁))
    (isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT (isProperHom_snd hf₂)) hf₁

/-- `pushQcqs_setupCube` for the cube with `Y₁` and `Y₂` exchanged. -/
theorem pushQcqs_swapCube_setupCube (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) :
    PushQcqs (swapCube (setupCube f₁ f₂ t)) :=
  pushQcqs_swapCube_setupCube_of_isNoetherianSpace f₁ f₂ t
    (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (isNoetherianSpace_of_isProperHom f₂ hS' hf₂)
    (isNoetherianSpace_of_isProperHom (pullback.snd f₁ t) hT (isProperHom_snd hf₁))
    (isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT (isProperHom_snd hf₂)) hf₂

/-- In the cube setup, `f'₁ : Y₁ ×_{S'} Y₂ ⟶ Y₂` is flat, as a base change of the flat `f₁`. -/
theorem isFlat_setupCube_f'₁ (hfl₁ : IsFlatHom f₁) :
    IsFlat B S hS (setupCube f₁ f₂ t).f'₁.hom :=
  IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ f₂) hfl₁

/-- In the cube setup, `f'₂ : Y₁ ×_{S'} Y₂ ⟶ Y₁` is flat, as a base change of the flat `f₂`. -/
theorem isFlat_setupCube_f'₂ (hfl₂ : IsFlatHom f₂) :
    IsFlat B S hS (setupCube f₁ f₂ t).f'₂.hom :=
  IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ f₂).flip hfl₂

/-- In the cube setup, `t' : Y₁ ×_{S'} Y₂ ×_{S'} T ⟶ Y₁ ×_{S'} Y₂` is quasi-compact: its source is
Noetherian (proper over `Y₂ ×_{S'} T`) and its target quasi-separated. -/
theorem isQuasiCompact_setupCube_t' (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) :
    IsQuasiCompact B S hS (setupCube f₁ f₂ t).t'.hom := by
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  exact (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS)
    (pullback f₁ f₂).2
    hW.2.1 hWT.1 (cubeMap f₁ f₂ t).hom

/-- In the cube setup, `t'` is quasi-separated: its source is quasi-separated. -/
theorem isQuasiSeparated_setupCube_t' (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) :
    IsQuasiSeparated B S hS (setupCube f₁ f₂ t).t'.hom := by
  have hY₂T := isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  exact (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS)
    (pullback (pullback.snd f₁ t) (pullback.snd f₂ t)).2 hWT.2.1
    (cubeMap f₁ f₂ t).hom

end Hypotheses

/-! ### The mate of the base change morphism of the right adjoints -/

section Proposition105

/-- **Proposition 10.5** (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`).  Let `C`
be a cube of algebraic spaces (`FMCube`) with `f'₁`, `f'₂` flat and `f'_i`, `g'_i`, `t_i`, `t'`
quasi-compact and quasi-separated, and `K, K' ∈ D_qc(Y₁ ×_S Y₂)`.  For **every** pair of
adjunctions `Φ_K ⊣ Φ_{K'}` on `D_qc` and `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` on `D_qc`, the left mate
`λ^K : Φ_{L(t')^*K} L t₁^* ⟶ L t₂^* Φ_K` of the isomorphism
`α^{K'} : L t₁^* Φ_{K'} ⟶ Φ_{L(t')^*K'} L t₂^*` (Lemma 6.11 for `K'`, in the exchanged cube) is an
isomorphism.

The proof (`isIso_mateEquiv_symm_of_isIso`) uses only that
`β^{K'} : Φ_{K'} R(t₂)_* ⟶ R(t₁)_* Φ_{L(t')^*K'}` is invertible and is the mate of `α^{K'}`.

General form: it holds for every `K, K' ∈ D_qc` and every pair of adjunctions `Φ_K ⊣ Φ_{K'}`,
`Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}`; the kernel `K' = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})` has them
(`BaseChange.exists_adjunction_rightAdjointKernel`,
`BaseChange.rightAdjointKernel_baseChange`). -/
@[paper GL26 "prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms"
  "any K, K' ∈ D_qc and any adjunctions"]
theorem isIso_mateEquiv_symm_alphaQc (C : FMCube (AlgebraicSpaces B S hS)) (hC : PushQcqs C)
    (hC' : PushQcqs (swapCube C)) {K K' : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K)
    (hK' : Dqc C.Y₁₂ K') (hfl₁ : IsFlat B S hS C.f'₁.hom) (hfl₂ : IsFlat B S hS C.f'₂.hom)
    (hqc : IsQuasiCompact B S hS C.t'.hom) (hqs : IsQuasiSeparated B S hS C.t'.hom)
    (adj : PhiQc hC hK ⊣ PhiQc hC' hK')
    (adj' : PhiTQc hC hK ⊣ PhiTQc hC' hK') :
    IsIso ((mateEquiv adj adj').symm (alphaQc hC' hK')) := by
  obtain ⟨-, hβ, hmate⟩ := isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat hC' hK'
      hfl₂
    hfl₁ hqc hqs
  have hβ' : IsIso (mateEquiv (adjQc (swapCube C).t₁ hC'.qc_t₁ hC'.qs_t₁)
      (adjQc (swapCube C).t₂ hC'.qc_t₂ hC'.qs_t₂) (alphaQc hC' hK')) := by
    rw [hmate]
    exact hβ
  exact isIso_mateEquiv_symm_of_isIso adj adj' (adjQc (swapCube C).t₂ hC'.qc_t₂ hC'.qs_t₂)
    (adjQc (swapCube C).t₁ hC'.qc_t₁ hC'.qs_t₁) (alphaQc hC' hK') hβ'

end Proposition105

/-- **Remark 10.7** (`rem:ff_descent`).  For a cube of algebraic spaces and adjunctions
`Φ_K ⊣ Φ_{K'}`, `Φ_{L(t')^*K} ⊣ Φ_{L(t')^*K'}` on `D_qc`, with `η`, `ε` the
unit and counit of the first, `η'`, `ε'` those of the second and
`λ^K` the left mate of `α^{K'}`: for `E ∈ D_qc(Y₁)` and `A ∈ D_qc(Y₂)`,
`Φ_{L(t')^*K'}(λ^K_E) ∘ η'_{Lt₁^*E} = α^{K'}_{Φ_K(E)} ∘ Lt₁^*(η_E)` and
`Lt₂^*(ε_A) ∘ λ^K_{Φ_{K'}(A)} = ε'_{Lt₂^*A} ∘ Φ_{L(t')^*K}(α^{K'}_A)`: the two squares
`Adjunction.MateUnitCounitSquares adj adj' (alphaQc hC' hK')` for the pair of mates
`λ^K`, `α^{K'}`.  It holds for any `K, K' ∈ D_qc` and any pair
of adjunctions; the printed statement is the case `K' = K^r = 𝐑𝓗om(K, p₂^!𝒪_{Y₂})`.

The statement is `Adjunction.MateUnitCounitSquares` instantiated, whose fields `unit_comp` and
`counit_comp` are the two equations above; its category structures are those of the types of `adj`,
`adj'` and `alphaQc`.
Written out with `≫` elaborated afresh, the same equations reach `D_qc` through the other spelling
of the `𝒪`-modules (`SheafOfModules (ringedToposStructureRingSheaf …)` against AxiomMath's
`Modules`, equal by `rfl`), which the kernel checks only by unfolding the derived categories.

Source statement: Consider the situation as in
\Cref{prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms}. Denote $\epsilon$ and
$\epsilon^\prime$ respectively for the counits of the adjunctions $\Phi_K\dashv\Phi_{K^r}$ and
$\Phi_{\mathbf{L}(t^\prime)^\ast K}\dashv\Phi_{\mathbf{L}(t^\prime)^\ast K^r}$. By
\Cref{lem:morph_adj}, it follows that $\Phi_{\mathbf{L}(t^\prime)^\ast K^r} (\lambda^K) \circ
\eta^\prime \mathbf{L}t^\ast_1 = \alpha^{K^r} \Phi_K \circ \mathbf{L}t^\ast_1 (\eta)$ and
$\mathbf{L}t^\ast_2 (\epsilon) \circ \lambda^K\Phi_{K^r} = \epsilon^\prime \mathbf{L}t_2^\ast \circ
\Phi_{\mathbf{L}(t^\prime)^\ast K} (\alpha^{K^r})$. In other words, for $E\in
D_{\operatorname{qc}}(Y_1)$ and $A\in D_{\operatorname{qc}}(Y_2)$, the diagrams [the two squares of
these components] commute. -/
@[paper GL26 "rem:ff_descent"]
theorem mateUnitCounitSquares_alphaQc (C : FMCube (AlgebraicSpaces B S hS))
    (hC : PushQcqs C) (hC' : PushQcqs (swapCube C)) {K K' : D B S hS C.Y₁₂} (hK : Dqc C.Y₁₂ K)
    (hK' : Dqc C.Y₁₂ K') (adj : PhiQc hC hK ⊣ PhiQc hC' hK')
    (adj' : PhiTQc hC hK ⊣ PhiTQc hC' hK') :
    Adjunction.MateUnitCounitSquares adj adj' (alphaQc hC' hK') :=
  Adjunction.mateUnitCounitSquares adj adj' _

/-! ### Ascent of full faithfulness and of equivalences -/

section Proposition1012

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **Lemma 3.2 on `D_qc`** (`lem:quasi-affine_is_conservative`) for a base change `Y ×_{S'} T ⟶ Y`
of a quasi-affine `t : T ⟶ S'`: the pushforward `D_qc(Y ×_{S'} T) ⥤ D_qc(Y)` detects zero
objects. -/
theorem isZero_of_isZero_pushQcP_fst {Y : AlgebraicSpaces B S hS} (f : Y ⟶ S')
    (ht : AlgebraicSpace.IsQuasiAffineHom t) (hY : IsNoetherianSpace Y)
    (hYT : IsNoetherianSpace (pullback f t))
    (hqc : IsQuasiCompact B S hS (pullback.fst f t).hom)
    (hqs : IsQuasiSeparated B S hS (pullback.fst f t).hom)
    (E : (Dqc (pullback f t)).FullSubcategory)
    (hE : IsZero ((pushQcP (pullback.fst f t) hqc hqs).obj E)) : IsZero E := by
  have hqa : AlgebraicSpace.IsQuasiAffineHom (pullback.fst f t) :=
    AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f t).flip) ht
  exact IsZero.of_full_of_faithful_of_isZero (Dqc _).ι E
    (DCAG.AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom _ hqa
      hYT.1 hYT.2.1 hY.2.1 E.obj E.property ((isZero_pushQcP_obj_iff _ hqc hqs E).1 hE))

/-- In the cube setup, the base change morphism `α^K : L t₂^* Φ_K ⟶ Φ_{L(t')^*K} L t₁^*` and its
mate `β^K : Φ_K R(t₁)_* ⟶ R(t₂)_* Φ_{L(t')^*K}` are invertible at every object of `D_qc`. -/
theorem isIso_app_alphaQc_and_mateEquiv (hS' : IsNoetherianSpace S')
    (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K)
    (hC : PushQcqs (setupCube f₁ f₂ t)) :
    (∀ X, IsIso ((alphaQc hC hKq).app X)) ∧
      ∀ X, IsIso ((mateEquiv (adjQc (setupCube f₁ f₂ t).t₁ hC.qc_t₁ hC.qs_t₁)
        (adjQc (setupCube f₁ f₂ t).t₂ hC.qc_t₂ hC.qs_t₂) (alphaQc hC hKq)).app X) := by
  obtain ⟨hα, hβ, hmate⟩ := isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat hC hKq
    (isFlat_setupCube_f'₁ f₁ f₂ t hfl₁) (isFlat_setupCube_f'₂ f₁ f₂ t hfl₂)
    (isQuasiCompact_setupCube_t' f₁ f₂ t hS' hT hf₁ hf₂)
    (isQuasiSeparated_setupCube_t' f₁ f₂ t hT hf₁ hf₂)
  refine ⟨fun X ↦ inferInstance, ?_⟩
  rw [hmate]
  exact fun X ↦ inferInstance

/-- In the cube setup, `Φ_{L(t')^*K}` on `D_qc` has a right adjoint (`BaseChange.transformAdj`). -/
theorem isLeftAdjoint_phiTQc (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K)
    (hC : PushQcqs (setupCube f₁ f₂ t)) : (PhiTQc hC hKq).IsLeftAdjoint := by
  have hY₁T := isNoetherianSpace_of_isProperHom (pullback.snd f₁ t) hT (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  have hp₁T := BaseChange.isQcqsHom_fst (pullback.snd f₁ t) (pullback.snd f₂ t) hY₁T hWT
    (isProperHom_snd hf₂)
  have hp₂T := BaseChange.isQcqsHom_snd (pullback.snd f₁ t) (pullback.snd f₂ t) hY₂T hWT
    (isProperHom_snd hf₁)
  let adj := BaseChange.transformAdj
    (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hp₁T.qc hp₁T.qs hp₂T
    (coheratorAdj _ hWT.1 hWT.2.1) ((pullQc (cubeMap f₁ f₂ t)).obj ⟨K, hKq⟩)
  exact (adj.ofNatIsoLeft (phiTQcIso hC hKq).symm).isLeftAdjoint

/-- **Ascent on `D_qc`** ([GL26, Proposition 10.12], in the proof): in the cube setup with `t`
quasi-affine, if
`Φ_K` is fully faithful (resp. an equivalence) on `D_qc`, so is `Φ_{L(t')^*K}`.  No hypothesis on
`K` beyond `K ∈ D_qc`. -/
theorem fullyFaithfulOn_and_isEquivalenceOn_dqc_fibreTransform_of_isQuasiAffineHom
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : AlgebraicSpace.IsQuasiAffineHom t) {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K) :
    (FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) →
      FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K)) ∧
    (IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) →
      IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ t K)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hY₁T := isNoetherianSpace_of_isProperHom (pullback.snd f₁ t) hT (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hC := pushQcqs_setupCube f₁ f₂ t hS' hT hf₁ hf₂
  obtain ⟨hα, hβ⟩ := isIso_app_alphaQc_and_mateEquiv f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ hKq hC
  have hcons₁ := isZero_of_isZero_pushQcP_fst t f₁ ht hY₁ hY₁T hC.qc_t₁ hC.qs_t₁
  have hcons₂ := isZero_of_isZero_pushQcP_fst t f₂ ht hY₂ hY₂T hC.qc_t₂ hC.qs_t₂
  have := isLeftAdjoint_phiTQc f₁ f₂ t hT hf₁ hf₂ hKq hC
  let adj' := Adjunction.ofIsLeftAdjoint (PhiTQc hC hKq)
  have : (Dqc Y₂).IsClosedUnderIsomorphisms := AlgebraicSpace.instIsClosedUnderIsomorphismsDqc
    Y₂
  have : (Dqc (pullback f₂ t)).IsClosedUnderIsomorphisms :=
    AlgebraicSpace.instIsClosedUnderIsomorphismsDqc _
  let e : PhiQc hC hKq ⋙ (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ K :=
    Functor.isoWhiskerRight (phiQcIso hC hKq) _ ≪≫ transformDqcIso f₁ f₂ _ _ ⟨K, hKq⟩
  let e' : PhiTQc hC hKq ⋙ (Dqc (pullback f₂ t)).ι ≅
      (Dqc (pullback f₁ t)).ι ⋙ IntegralTransform.fibreTransform f₁ f₂ t K :=
    Functor.isoWhiskerRight (phiTQcIso hC hKq) _ ≪≫ fibreTransformDqcIso f₁ f₂ t _ _ ⟨K, hKq⟩
  rw [fullyFaithfulOn_dqc_iff e, fullyFaithfulOn_dqc_iff e', isEquivalenceOn_dqc_iff e,
    isEquivalenceOn_dqc_iff e']
  exact ⟨fun ⟨_, _⟩ ↦ fullyFaithful_of_mates _ _ (alphaQc hC hKq) hα hβ hcons₁ adj',
    fun _ ↦ isEquivalence_of_mates _ _ (alphaQc hC hKq) hα hβ hcons₁ hcons₂ adj'⟩

/-- **Proposition 10.12** (`prop:ascending`), both cases: in the cube setup with `t` quasi-affine
and `K` pseudo-coherent and relatively perfect over both factors, if `Φ_K` is fully faithful, resp.
an equivalence, on `D^b_coh`, so is `Φ_{L(t')^*K}`.  Full faithfulness and equivalence on `D^b_coh`
and on `D_qc` agree, for `K` as for `L(t')^*K` (Lemma 10.9), and they ascend on `D_qc`. -/
theorem fullyFaithfulOn_and_isEquivalenceOn_dbCoh_fibreTransform_of_isQuasiAffineHom
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : AlgebraicSpace.IsQuasiAffineHom t) {K : D B S hS (pullback f₁ f₂)} (hKq : Dqc _ K)
    (hKpc : AlgebraicSpace.IsPseudoCoherent _ K) (h1 : IsRelPerfOverFst f₁ f₂ K)
    (h2 : IsRelPerfOverSnd f₁ f₂ K) :
    (FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) →
      FullyFaithfulOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ t K)) ∧
    (IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) →
      IsEquivalenceOn (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ t K)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hY₁T := isNoetherianSpace_of_isProperHom (pullback.snd f₁ t) hT (isProperHom_snd hf₁)
  have hY₂T := isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hbase := ffOrEquivOn_dqc_dbCoh_perf_core_tfae
    f₁ f₂ hS' hY₁ hY₂ hf₁ hf₂ hKq hKpc h1 h2
  have h1T := isRelPerfOverFst_baseChangeKernel
    f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht h1
  have h2T := isRelPerfOverSnd_baseChangeKernel
    f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht h2
  have hTl := ffOrEquivOn_dqc_dbCoh_perf_core_tfae
    (pullback.snd f₁ t) (pullback.snd f₂ t) hT hY₁T hY₂T
    (isProperHom_snd hf₁) (isProperHom_snd hf₂)
      (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ K hKq)
      (AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ K hKpc) h1T h2T
  have hasc := fullyFaithfulOn_and_isEquivalenceOn_dqc_fibreTransform_of_isQuasiAffineHom
    f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht hKq
  rw [IntegralTransform.fibreTransform_eq] at hasc ⊢
  exact ⟨fun h ↦ (hTl.1.out 1 2).1 (hasc.1 ((hbase.1.out 1 2).2 h)),
    fun h ↦ (hTl.2.2.out 1 2).1 (hasc.2 (hbase.2.1 h))⟩

end Proposition1012

section Ascent

/-- **Proposition 10.12** (`prop:ascending`).  In the cube setup with `t` quasi-affine (`S'`, `T`
Noetherian, `f_i` proper flat), let `K ∈ D_qc(Y₁ ×_{S'} Y₂)` be pseudo-coherent and relatively
perfect over each `Y_i`.  If `Φ_K` is fully faithful (`equiv = false`), resp. an equivalence
(`equiv = true`), on `D^b_coh`, then so is `Φ_{L(t')^*K}`.

Source statement: "Consider \Cref{setup:fm_cube_pullback} where $t$ is quasi-affine.  Let
$K\in D_{qc}(Y_1 \times_{S} Y_2)$ be pseudocoherent and relatively perfect over each $Y_i$.  If
$\Phi_K$ is fully faithful (resp. an equivalence) on $D^b_{coh}$, then so is
$\Phi_{\mathbf{L}(t^\prime)^\ast K}$." -/
@[paper GL26 "prop:ascending"]
theorem ascent_dbCoh_quasiAffine
    {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : AlgebraicSpace.IsQuasiAffineHom t)
    (K : D B S hS (pullback f₁ f₂)) (hKq : Dqc _ K) (hKpc : AlgebraicSpace.IsPseudoCoherent _ K)
    (h1 : IsRelPerfOverFst f₁ f₂ K) (h2 : IsRelPerfOverSnd f₁ f₂ K) (equiv : Bool)
    (h : FFOrEquivOn equiv (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K)) :
    FFOrEquivOn equiv (DbCoh _) (DbCoh _) (IntegralTransform.fibreTransform f₁ f₂ t K) := by
  have hc := fullyFaithfulOn_and_isEquivalenceOn_dbCoh_fibreTransform_of_isQuasiAffineHom f₁ f₂ t
    hS' hT hf₁ hfl₁ hf₂ hfl₂ ht hKq hKpc h1 h2
  cases equiv
  · simp only [ffOrEquivOn_false] at h ⊢
    exact hc.1 h
  · simp only [ffOrEquivOn_true] at h ⊢
    exact hc.2 h

end Ascent

end DCAG.Equivalence
