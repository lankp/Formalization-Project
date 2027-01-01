/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.BaseSpace.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Defs
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Smooth
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.NonVacuity
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.TorIndependent
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonVacuity
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Openness.Setup
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Basic

/-!
# Boundedness and coherence of integral transforms: identities and zero kernels

The hypotheses of the results of [GL26, §6] on kernels whose transforms preserve `D^b_coh`, and on
the base change of relative perfectness, hold for identity morphisms and for the zero kernel.  The
*cube setup* below is that of `BaseChange.IsFMCubeSetup` ([GL26, Setup 2.20]): `f₁`, `f₂` proper and
flat over a Noetherian `S'`, and `t : T ⟶ S'` with `T` Noetherian.

* **Lemma 6.10** (`isTorIndependentSquare_cube_faces_of_isFlatHom`): its hypotheses are "`f₁`, `f₂`
  flat"; identities are flat (`AlgebraicSpace.isFlatHom_id`).
  `nonVacuity_isTorIndependentSquare_cube_faces_of_isFlatHom` exhibits two of the six faces of the
  identity cube as tor-independent squares, so `IsTorIndependentSquare` is inhabited.
* **Proposition 6.8** (`transformOver_preserves_dbCoh_of_isRelativelyPerfect`,
  `isRelativelyPerfect_iff_transformOver_preserves_dbCoh`): over an affine, locally Noetherian base
  scheme `S`, the base space is Noetherian, its identity is proper, and the zero kernel on `S ×_S S`
  is in `D_qc`, pseudo-coherent and `p₁`-perfect (`setup_hypotheses_satisfiable`);
  `D^b_coh` contains the zero object (`dbCoh_of_isZero`).
  `nonVacuity_isRelativelyPerfect_iff_transformOver_preserves_dbCoh`.  Condition (2) of the
  proposition, `Φ_K(D^b_coh(Y₁)) ⊆ D^b_coh(Y₂)`,
  holds for the zero kernel (`nonVacuity_transformOver_preserves_dbCoh_of_isZero`), and
  the notion of compact generator in Lemma 6.1 (`exists_isGE_iff_forall_shift_hom_eq_zero`,
  `BaseChange/BoundedCoherent/GeneratorBoundedBelow.lean`) is satisfiable by
  `RelativelyQuasiPerfect.exists_isCompactGeneratorQc`.
* **Lemma 6.12** (`dbCohSupported_push_of_isProper`): same base and identity morphism; `Z = |S|` is
  closed and the zero object lies in `D^b_{coh,Z}` (`dbCohSupported_of_isZero`).
  `nonVacuity_dbCohSupported_push_of_isProper`.
* **Lemma 6.13** (`isRelPerfOver_and_isZero_fibreTransform_of_notMem`): for the zero kernel,
  `Supp(K) = ∅` (`supp_eq_empty_of_isZero`, from
  `AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`), so every point `p` of the base and
  every representative of it satisfy the hypothesis.
  `nonVacuity_isRelPerfOver_and_isZero_fibreTransform_of_notMem`.  (Points of `|S'|` have
  representatives: `AlgebraicSpace.Representative.exists_represents`.)

* **Proposition 6.15** (`isRelPerfOver_of_faithfullyFlat_baseChangeKernel`,
  `isRelPerfOverFst_of_closedFibres`, `isRelPerfOverSnd_of_closedFibres`): the cube setup is
  satisfiable
  (`setup_hypotheses_satisfiable`); an identity is faithfully flat
  (`isFlatHom_and_isSurjective_id`); for the zero kernel `K ∈ D^b_coh` and every `t`, `L(t')^*K` is
  zero, hence relatively perfect over both factors (`nonVacuity_isRelPerfOver_of_baseChangeKernel`),
  so the hypotheses of the three parts hold for every representative `t` of every point.
* **Lemma 6.14** (`fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom`) and **Theorem
  6.16** (`isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae`,
  `isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae`): the cube setup is satisfiable with a
  quasi-affine `t` (the identity, `setup_hypotheses_satisfiable`); the zero kernel lies
  in `D^-_coh` and `D^b_coh` and is relatively perfect over both factors
  (`nonVacuity_fibreTransform_preserves_dbCoh_and_perf`), and all six conditions of Theorem 6.16
  hold for it (`nonVacuity_isRelPerfOver_of_baseChangeKernel`, `isFlatHom_and_isSurjective_id`;
  every point has a representative, and a morphism from a field to a quasi-separated space is
  quasi-affine, `AlgebraicSpace.Representative.isQuasiAffineHom_hom`).
* **Corollary 1.4** (`isRelativelyPerfect_iff_transformOver_preserves`,
  `BaseChange/BoundedCoherent/PreservationCriterion.lean`): the base space is
  Noetherian and its identity proper
  (`nonVacuity_isRelativelyPerfect_iff_transformOver_preserves_dbCoh`), and the zero kernel lies in
  `D^-_coh` (`nonVacuity_fibreTransform_preserves_dbCoh_and_perf`).
* **Corollary 6.18** (`isRelPerfOver_baseChangeKernel_of_isNoetherianSpace`,
  `BaseChange/BoundedCoherent/NoetherianBaseChange.lean`) and **Theorem 1.5**
  (`isRelPerfOver_baseChangeKernel_tfae`,
  `BaseChange/BoundedCoherent/BaseChangeCoherent.lean`): the cube setup is satisfiable
  (`setup_hypotheses_satisfiable`), the zero kernel lies in `D^b_coh` and is relatively
  perfect over both factors (`nonVacuity_fibreTransform_preserves_dbCoh_and_perf`), and the four
  conditions of Theorem 1.5 hold for it (`nonVacuity_isRelPerfOver_of_baseChangeKernel`,
  `isFlatHom_and_isSurjective_id`).  A Noetherian algebraic space has an étale surjective chart from
  an affine scheme (`RelativelyPerfect.exists_affine_etale_chart`), so the hypotheses of
  `isNoetherianSpace_yonedaSpace_of_isEtale` and of the two `…_of_cover` lemmas are satisfiable.

## Main results

* `DCAG.Examples.nonVacuity_isTorIndependentSquare_cube_faces_of_isFlatHom`: non-vacuity
  of Lemma 6.10.
* `DCAG.Examples.nonVacuity_isRelativelyPerfect_iff_transformOver_preserves_dbCoh`:
  non-vacuity of Proposition 6.8.
* `DCAG.Examples.nonVacuity_dbCohSupported_push_of_isProper`: non-vacuity of
  `dbCohSupported_push_of_isProper` (Lemma 6.12): the identity of a Noetherian space is proper, and
  the zero object has coherent cohomology and support in every closed `Z`.
* `DCAG.Examples.nonVacuity_transformOver_preserves_dbCoh_of_isZero`: non-vacuity of
  condition (2) of Proposition 6.8 (the hypothesis of
  `isRelativelyPerfect_of_transformOver_preserves_dbCoh`).
* `DCAG.Examples.nonVacuity_isRelPerfOver_and_isZero_fibreTransform_of_notMem`:
  non-vacuity of Lemma 6.13.
* `DCAG.Examples.isFlatHom_and_isSurjective_id`: a faithfully flat morphism exists: the
  identity of an algebraic space is flat and surjective on points.
* `DCAG.Examples.nonVacuity_isRelPerfOver_of_baseChangeKernel`: non-vacuity of Proposition
  6.15.
* `DCAG.Examples.nonVacuity_fibreTransform_preserves_dbCoh_and_perf`: non-vacuity of Lemma
  6.14 and of Theorem 6.16.

## References

* [GL26] Proposition 6.2, Lemmas 6.10, 6.12, 6.13, 6.14, Propositions 6.8, 6.15 and Theorem 6.16.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.BaseChange
open DCAG.AlgebraicSpace DCAG.RelativelyPerfect
open DCAG.IntegralTransform DCAG.Openness

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Lemma 6.10**: for the cube of identities of any algebraic space, the face
`X ×_X X` and one of the faces through `t'` are tor-independent squares (identities are flat). -/
theorem nonVacuity_isTorIndependentSquare_cube_faces_of_isFlatHom
    (X : AlgebraicSpaces B S hS) :
    IsTorIndependentSquare (pullback.fst (𝟙 X) (𝟙 X)) (pullback.snd (𝟙 X) (𝟙 X)) (𝟙 X) (𝟙 X) ∧
      IsTorIndependentSquare (cubeMap (𝟙 X) (𝟙 X) (𝟙 X))
        (pullback.fst (pullback.snd (𝟙 X) (𝟙 X)) (pullback.snd (𝟙 X) (𝟙 X)))
        (pullback.fst (𝟙 X) (𝟙 X)) (pullback.fst (𝟙 X) (𝟙 X)) :=
  have h := isTorIndependentSquare_cube_faces_of_isFlatHom (AlgebraicSpace.isFlatHom_id X)
      (AlgebraicSpace.isFlatHom_id X) (𝟙 X)
  ⟨h.1, h.2.2.2.2.1⟩

section

variable (B S hS)

/-- **Non-vacuity of Proposition 6.8**: over an affine, locally Noetherian base scheme, the base
space `S'` is Noetherian, `𝟙 S'` is proper, every zero kernel on `S' ×_{S'} S'` is in `D_qc`,
pseudo-coherent and `p₁`-perfect, and zero objects lie in `D^b_coh(S')`. -/
theorem nonVacuity_isRelativelyPerfect_iff_transformOver_preserves_dbCoh [IsAffine S]
    [IsLocallyNoetherian S] :
    IsNoetherianSpace (AlgebraicSpace.baseSpace B S hS) ∧ IsProperHom
      (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
      (∀ K : D B S hS (pullback (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (𝟙 (AlgebraicSpace.baseSpace B S hS))), IsZero K →
        Dqc _ K ∧ AlgebraicSpace.IsPseudoCoherent _ K ∧
          RelativelyPerfect.IsRelativelyPerfect (pullback.fst (𝟙 (AlgebraicSpace.baseSpace B S hS))
            (𝟙 (AlgebraicSpace.baseSpace B S hS))) K) ∧
      ∀ A : D B S hS (AlgebraicSpace.baseSpace B S hS), IsZero A → DbCoh _ A :=
  have h := setup_hypotheses_satisfiable B S hS
  ⟨h.1, h.2.1, fun K hK ↦ ⟨(h.2.2.2.2.2 K hK).1, (h.2.2.2.2.2 K hK).2.1,
    (h.2.2.2.2.2 K hK).2.2.2.1⟩, fun _ hA ↦ dbCoh_of_isZero hA⟩

/-- **Non-vacuity of Lemma 6.12**: over an affine, locally Noetherian base scheme, `𝟙 S'` is a
proper morphism to a Noetherian space, `Z = |S'|` is closed and zero objects lie in
`D^b_{coh,Z}(S')`. -/
theorem nonVacuity_dbCohSupported_push_of_isProper [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherianSpace (AlgebraicSpace.baseSpace B S hS) ∧ IsProperHom
      (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
      IsClosed (Set.univ : Set (Pts (AlgebraicSpace.baseSpace B S hS))) ∧
      ∀ E : D B S hS (AlgebraicSpace.baseSpace B S hS), IsZero E → DbCohSupported _ Set.univ E :=
  have h := setup_hypotheses_satisfiable B S hS
  ⟨h.1, h.2.1, isClosed_univ,
    fun _ hE ↦ dbCohSupported_of_isZero hE⟩

end

/-- **Non-vacuity of condition (2) of Proposition 6.8** (the hypothesis of
`isRelativelyPerfect_of_transformOver_preserves_dbCoh`): the integral transform with a zero kernel
sends `D^b_coh(Y₁)` (indeed everything) into `D^b_coh(Y₂)`, since `Φ_0 = 0`. -/
theorem nonVacuity_transformOver_preserves_dbCoh_of_isZero {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ :
    Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') {K : D B S hS (pullback f₁ f₂)} (hK : IsZero K) (A : D B S hS Y₁) :
    DbCoh Y₂ ((transformOver f₁ f₂ K).obj A) :=
  dbCoh_of_isZero (isZero_spanTransform_obj _ _ hK A)

/-- **Non-vacuity of Lemma 6.13**: for a zero kernel `K`, every representative `x` of every point
satisfies the hypothesis `[x] ∉ (f₁ ∘ p₁)(Supp(K))` (`p₁ = pullback.fst f₁ f₂`), since
`Supp(K) = ∅`. -/
theorem nonVacuity_isRelPerfOver_and_isZero_fibreTransform_of_notMem
    {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    {K : D B S hS (pullback f₁ f₂)} (hK : IsZero K) (x : Representative S') :
    x.point ∉ ptsMap (pullback.fst f₁ f₂ ≫ f₁) '' supp _ K := by
  rw [supp_eq_empty_of_isZero hK, Set.image_empty]
  exact Set.notMem_empty _

/-- **A faithfully flat morphism exists**: the identity of an algebraic space is flat
and surjective on points. -/
theorem isFlatHom_and_isSurjective_id (X : AlgebraicSpaces B S hS) :
    IsFlatHom (𝟙 X) ∧ IsSurjective B S hS (𝟙 X : X ⟶ X).hom :=
  ⟨AlgebraicSpace.isFlatHom_id X, AlgebraicSpace.isSurjective_id X⟩

/-- **Non-vacuity of Proposition 6.15**: for a zero kernel `K` and every `t : T ⟶ S'`,
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` and `L(t')^*K` is zero, hence relatively perfect over
`Y₁ ×_{S'} T` and over `Y₂ ×_{S'} T`: the hypotheses of parts (1), (2), (3) hold. -/
theorem nonVacuity_isRelPerfOver_of_baseChangeKernel {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁
    ⟶ S')
    (f₂ : Y₂ ⟶ S') (t : T ⟶ S') {K : D B S hS (pullback f₁ f₂)} (hK : IsZero K) :
    DbCoh _ K ∧
      IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
        (IntegralTransform.baseChangeKernel f₁ f₂ t K) ∧
      IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
        (IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
  have hz : IsZero (IntegralTransform.baseChangeKernel f₁ f₂ t K) := isZero_pull_obj _ hK
  ⟨dbCoh_of_isZero hK, isRelativelyPerfect_of_isZero _ hz, isRelativelyPerfect_of_isZero _ hz⟩

/-- **Non-vacuity of Lemma 6.14 and of Theorem 6.16**: a zero kernel lies in
`D^-_coh(Y₁ ×_{S'} Y₂)` and in `D^b_coh(Y₁ ×_{S'} Y₂)` and is relatively perfect over `Y₁` and over
`Y₂`. -/
theorem nonVacuity_fibreTransform_preserves_dbCoh_and_perf {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ :
    Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    {K : D B S hS (pullback f₁ f₂)} (hK : IsZero K) :
    DminusCoh _ K ∧ DbCoh _ K ∧ IsRelPerfOverFst f₁ f₂ K ∧ IsRelPerfOverSnd f₁ f₂ K :=
  ⟨dminusCoh_of_isZero hK, dbCoh_of_isZero hK, isRelativelyPerfect_of_isZero _ hK,
    isRelativelyPerfect_of_isZero _ hK⟩

end DCAG.Examples
