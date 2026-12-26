/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.DerivedCategory.Triangulated.Defs
public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.BaseChange.BoundedCoherent.Preservation
public import FourierMukai.BaseChange.BoundedCoherent.TorIndependent
public import FourierMukai.BaseChange.Properness.PerfectnessCoincide
public import FourierMukai.IntegralTransform.Kernels.Induced
public import FourierMukai.RelativelyPerfect.Locality
public import FourierMukai.RelativelyQuasiPerfect.Preservation
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ProperFlatSingleDegreeRankLocus
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.DerivedPullback
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSheafHom
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence
public import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependenceComp
public import StacksFrontier.CategoryTheory.Adjunction.PullbackInternalHomPushforward
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.AssociativityGeneral

/-!
# GL26 Lemma 6.14: base change of a relatively perfect kernel along a quasi-affine morphism

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §6
(`sec:properness`), over algebraic spaces.

**Lemma 6.14** (`lem:induced_dbcoh_perf_preservation_upon_pullback_with_t_affine`): in Setup 2.20
(`setup:fm_cube_pullback`: `t : T ⟶ S` a morphism of Noetherian algebraic spaces,
`f_i : Y_i ⟶ S` proper and flat) with `t` quasi-affine, let `K ∈ D^-_coh(Y₁ ×_S Y₂)`.  If `K` is
relatively perfect over `Y₁` (resp. over `Y₂`), then `Φ_{L(t')^*K}` restricts to an exact functor
on `D^b_coh` (resp. on `Perf`).

## Main results

* `isRelativelyPerfect_pull_of_torIndependent`,
  `isRelativelyPerfect_pull_of_torIndependent_of_isQuasiAffineHom`: **GL26 Proposition 4.5**
  (`prop:relative_perfect_smooth_locality_ascent`) **for a tor-independent square, without flatness
  of `s`**: for a cartesian square `s' : W ⟶ Y`, `f' : W ⟶ U` over `f : Y ⟶ X`, `s : U ⟶ X` of
  quasi-compact quasi-separated spaces with `s` quasi-affine and `s`, `f` Tor independent, if `E` is
  `f`-perfect then `L(s')^*E` is `f'`-perfect.  The base change `Lf^*Rs_* ≅ R(s')_*L(f')^*` holds
  for a tor-independent square (Stacks 08IR).
* `isRelPerfOverFst_baseChangeKernel`, `isRelPerfOverSnd_baseChangeKernel`: in Setup 2.20 with
  `t` quasi-affine, if `K` is relatively perfect over `Y_i` then `L(t')^*K` is relatively perfect
  over `Y_i ×_S T`.  This is the implication (1) ⇒ (2) of GL26 Theorem 6.16
  (`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`), for every
  `K ∈ D_qc(Y₁ ×_S Y₂)`.
* `fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom`: `Φ_{L(t')^*K}` maps `D^b_coh`
  into `D^b_coh`, respectively `Perf` into `Perf`.
* `exists_isTriangulated_lift_transformOver_of_isQuasiAffineHom`: **Lemma 6.14**, as stated: the
  restricted functors are exact.

## Implementation notes

### Proof

1. the face of the cube over `Y_i` is cartesian (`isPullback_cubeMap_fst`,
   `isPullback_cubeMap_snd`) and tor-independent, the projection `Y₁ ×_S Y₂ ⟶ Y_i` being flat
   (base change of the flat `f_j`); `t_i` is quasi-affine (base change of `t`, Stacks 03WO); so
   `L(t')^*K` is relatively perfect over `Y_i ×_S T` by Proposition 4.5 for a tor-independent
   square;
2. over `Y₁`: `Φ_{L(t')^*K}(D^b_coh) ⊆ D^b_coh` by GL26 Proposition 6.8, (1) ⇒ (2)
   (`transformOver_preserves_dbCoh_of_isRelativelyPerfect`), `L(t')^*K` being
   pseudo-coherent (Stacks 08H4);
3. over `Y₂`: `L(t')^*K` is `q₂`-quasi-perfect by GL26 Lemma 5.7
   (`BaseChange.isQuasiPerfect_of_isRelativelyPerfect`), so
   `Φ_{L(t')^*K}(Perf) ⊆ Perf` by GL26 Proposition 5.6, (1) ⇒ (2)
   (`RelativelyQuasiPerfect.perf_transformOver_obj_of_isQuasiPerfect_snd`).

The restricted functors are exact because `Φ_{L(t')^*K}` is
(`IntegralTransform.isTriangulated_transformOver`) and `D^b_coh`, `Perf` are triangulated
subcategories (Mathlib's `ObjectProperty.isTriangulated_lift`).

* Lemma 5.7 rests on Proposition 3.12, (3) ⇒ (1) (`Perfectness.perf_of_tensorPointBounded`).
  Lemma 4.4 for quasi-affine morphisms is
  `RelativelyPerfect.pushReflectsBounded_of_isQuasiAffineHom`.
* Over `Y₁` only `f₂` flat is used, over `Y₂` only `f₁` flat;
  `fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom` is stated in Setup 2.20.
* The argument is that of `RelativelyPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom`, with
  Stacks 08IR in general (AxiomMath's
  `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`,
  `AlgebraicGeometry.Space.torIndependent_of_isFlat_left` and
  `AlgebraicGeometry.Space.TorIndependent.symm`) in place of flat base change.

### Non-vacuity

`FourierMukaiExamples/BaseChange/BoundedCoherent.lean`.

## References

* [GL26] Propositions 4.5, 5.6 and 6.8, Lemmas 5.7 and 6.14, Theorem 6.16.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03WO, 08H4, 08IP, 08IR.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace

open FourierMukai.IntegralTransform FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Proposition 4.5 for a tor-independent square -/

section Ascent

/-- **Proposition 4.5** (`prop:relative_perfect_smooth_locality_ascent`) **for a tor-independent
square, with the conclusion of Lemma 4.4 for `s'` as hypothesis**: let `s' : W ⟶ Y`, `f' : W ⟶ U`
be the fibered square of `f : Y ⟶ X` and `s : U ⟶ X`, with `s` quasi-compact and quasi-separated,
`X` quasi-compact, and `s`, `f` Tor independent (Stacks 08IP).  If `R(s')_*` reflects boundedness
on `D_qc(W)` and `E` is `f`-perfect, then `L(s')^*E` is `f'`-perfect.

`RelativelyPerfect.isRelativelyPerfect_pull_of_baseChangeIso` ([GL26, Proposition 4.5]) with Stacks
08IR for the tor-independent square;
`RelativelyPerfect.isRelativelyPerfect_pull_of_pushReflectsBounded` is the case "`s` flat". -/
theorem isRelativelyPerfect_pull_of_torIndependent {Y X U W : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s)
    (hsqc : IsQuasiCompact B S hS s.hom) (hsqs : IsQuasiSeparated B S hS s.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hTor : TorIndependent U.2 Y.2 X.2 s.hom f.hom)
    (hrefl : PushReflectsBounded s') {E : D B S hS Y}
    (hE : RelativelyPerfect.IsRelativelyPerfect f E) :
    RelativelyPerfect.IsRelativelyPerfect f' ((pull s').obj E) :=
  isRelativelyPerfect_pull_of_baseChangeIso f s sq hsqc hsqs hXqc
    (fun A hA ↦ ⟨@asIso _ _ _ _ _
      (isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS _ _ _ _ sq.flip hsqc hsqs hTor
        A hA)⟩)
    hrefl hE

/-- **Proposition 4.5** (`prop:relative_perfect_smooth_locality_ascent`) **for a tor-independent
square, from Lemma 4.4** (`RelativelyPerfect.pushReflectsBounded_of_isQuasiAffineHom`): let
`f : Y ⟶ X` be a morphism of quasi-compact quasi-separated algebraic spaces, `s : U ⟶ X` a
quasi-affine morphism from a quasi-compact quasi-separated algebraic space, Tor independent of `f`,
and `s' : W ⟶ Y`, `f' : W ⟶ U` the fibered square.  If `E` is `f`-perfect, then `L(s')^*E` is
`f'`-perfect.

Holds without flatness of `s`; implies the printed statement, `s` flat being Tor independent of `f`.
-/
theorem isRelativelyPerfect_pull_of_torIndependent_of_isQuasiAffineHom
    {Y X U W : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hUqc : IsQuasiCompactSpace B S hS U.1) (hUqs : IsQuasiSeparatedSpace U)
    (hTor : TorIndependent U.2 Y.2 X.2 s.hom f.hom) (hsqa : AlgebraicSpace.IsQuasiAffineHom s)
    {E : D B S hS Y} (hE : RelativelyPerfect.IsRelativelyPerfect f E) :
    RelativelyPerfect.IsRelativelyPerfect f' ((pull s').obj E) := by
  have hsqc := (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS)
    B.contains_terminal X.2 hXqs
    hUqc s.hom
  have hsqs := (AlgebraicGeometry.Space.isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S
    hS) B.contains_terminal U.2 hUqs s.hom
  have sq' := AlgebraicSpaces.isPullback_hom B S hS sq.flip
  have hs'qc : IsQuasiCompact B S hS s'.hom := isQuasiCompact_of_isPullback B S hS sq' hsqc
  have hs'qs : IsQuasiSeparated B S hS s'.hom := isQuasiSeparated_of_isPullback B S hS sq' hsqs
  have hs'qa : AlgebraicSpace.IsQuasiAffineHom s' :=
    AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
    sq' hsqa
  exact isRelativelyPerfect_pull_of_torIndependent f s sq
    hsqc hsqs hXqc hTor
    (RelativelyPerfect.pushReflectsBounded_of_isQuasiAffineHom s'
      ⟨(AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact B S hS) Y.2 hYqc _
      hs'qc,
      isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS B.contains_terminal W.2 hYqs hs'qs,
        hYqs, hs'qc,
      hs'qs⟩ hYqc hs'qa) hE

end Ascent

/-! ### The cube: base change of a relatively perfect kernel along a quasi-affine `t` -/

section Cube

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **Quasi-affine base change of relative perfectness, over `Y₁`** (GL26 Theorem 6.16,
`thm:bounded_pseudocoherence_perfectness_faithfully_flat_affine`, (1) ⇒ (2); the first step of
Lemma 6.14).  Let `t : T ⟶ S'` be a quasi-affine morphism of Noetherian algebraic spaces,
`f₁ : Y₁ ⟶ S'` proper and `f₂ : Y₂ ⟶ S'` proper and flat.  If `K` is relatively perfect over `Y₁`,
then `L(t')^*K` is relatively perfect over `Y₁ ×_{S'} T`.

Proposition 4.5 for the face of the cube over `Y₁`
(`isRelativelyPerfect_pull_of_torIndependent_of_isQuasiAffineHom`): `t₁` is quasi-affine and Tor
independent of the flat `p₁ = pullback.fst f₁ f₂`, the situation of Lemma 6.14 and of Theorem 6.16,
(1) ⇒ (2); no hypothesis on `K` is needed. -/
theorem isRelPerfOverFst_baseChangeKernel (hS' : IsNoetherianSpace S')
    (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (hfl₂ : IsFlatHom f₂) (ht : AlgebraicSpace.IsQuasiAffineHom t) {K : D B S hS (pullback f₁ f₂)}
    (hK : IsRelPerfOverFst f₁ f₂ K) :
    IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
      (IntegralTransform.baseChangeKernel f₁ f₂ t K) := by
  have hY₁ := isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hW := isNoetherianSpace_of_isProperHom (pullback.fst f₁ f₂) hY₁ (isProperHom_fst hf₂)
  have hU := isNoetherianSpace_of_isProperHom (pullback.snd f₁ t) hT (isProperHom_snd hf₁)
  have hfl : IsFlatHom (pullback.fst f₁ f₂) :=
    IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ f₂).flip hfl₂
  exact isRelativelyPerfect_pull_of_torIndependent_of_isQuasiAffineHom
    (pullback.fst f₁ f₂) (pullback.fst f₁ t) (isPullback_cubeMap_fst f₁ f₂ t) hW.1 hW.2.1 hY₁.1
    hY₁.2.1 hU.1 hU.2.1
    (Space.TorIndependent.symm B S hS
      (Space.torIndependent_of_isFlat_left (pullback.fst f₁ f₂) (pullback.fst f₁ t) hfl))
    (AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₁ t).flip) ht) hK

/-- **Quasi-affine base change of relative perfectness, over `Y₂`**: let `t : T ⟶ S'` be a
quasi-affine morphism of Noetherian algebraic spaces, `f₁ : Y₁ ⟶ S'` proper and flat and
`f₂ : Y₂ ⟶ S'` proper.  If `K` is relatively perfect over `Y₂`, then `L(t')^*K` is relatively
perfect over `Y₂ ×_{S'} T`.  As `isRelPerfOverFst_baseChangeKernel`, for the face of the cube
over `Y₂`. -/
theorem isRelPerfOverSnd_baseChangeKernel (hS' : IsNoetherianSpace S')
    (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (ht : AlgebraicSpace.IsQuasiAffineHom t) {K : D B S hS (pullback f₁ f₂)}
    (hK : IsRelPerfOverSnd f₁ f₂ K) :
    IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
      (IntegralTransform.baseChangeKernel f₁ f₂ t K) := by
  have hY₂ := isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂ (isProperHom_snd hf₁)
  have hU := isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hfl : IsFlatHom (pullback.snd f₁ f₂) :=
    IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ f₂) hfl₁
  exact isRelativelyPerfect_pull_of_torIndependent_of_isQuasiAffineHom
    (pullback.snd f₁ f₂) (pullback.fst f₂ t) (isPullback_cubeMap_snd f₁ f₂ t) hW.1 hW.2.1 hY₂.1
    hY₂.2.1 hU.1 hU.2.1
    (Space.TorIndependent.symm B S hS
      (Space.torIndependent_of_isFlat_left (pullback.snd f₁ f₂) (pullback.fst f₂ t) hfl))
    (AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS (IsPullback.of_hasPullback f₂ t).flip) ht) hK

/-! ### Lemma 6.14 -/

/-- **The objects in Lemma 6.14 of [GL26]**: in Setup 2.20 with `t` quasi-affine, let
`K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`.  If `K` is relatively perfect over `Y₁`, then `Φ_{L(t')^*K}` maps
`D^b_coh(Y₁ ×_{S'} T)` into `D^b_coh(Y₂ ×_{S'} T)`; if `K` is relatively perfect over `Y₂`, it maps
`Perf(Y₁ ×_{S'} T)` into `Perf(Y₂ ×_{S'} T)`. -/
theorem fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom (hS' : IsNoetherianSpace S')
    (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : AlgebraicSpace.IsQuasiAffineHom t) {K : D B S hS (pullback f₁ f₂)} (hK : DminusCoh _ K) :
    (IsRelPerfOverFst f₁ f₂ K → ∀ A : D B S hS (pullback f₁ t), DbCoh _ A →
        DbCoh (pullback f₂ t) ((IntegralTransform.fibreTransform f₁ f₂ t K).obj A)) ∧
      (IsRelPerfOverSnd f₁ f₂ K → ∀ A : D B S hS (pullback f₁ t), Perf _ A →
        Perf (pullback f₂ t) ((IntegralTransform.fibreTransform f₁ f₂ t K).obj A)) := by
  have hY₁ := isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hW := isNoetherianSpace_of_isProperHom (pullback.fst f₁ f₂) hY₁ (isProperHom_fst hf₂)
  have hKq : Dqc _ K := dqc_of_dminusCoh hK
  have hKpc : AlgebraicSpace.IsPseudoCoherent _ K := isPseudoCoherent_of_dminusCoh hW hK
  have hK'q : Dqc _ (IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ K hKq
  have hK'pc : AlgebraicSpace.IsPseudoCoherent _ (IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
    AlgebraicGeometry.Space.isPseudoCoherent_smallEtaleDerivedModulePullback _ K hKpc
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · exact transformOver_preserves_dbCoh_of_isRelativelyPerfect
      (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
      (isProperHom_snd hf₂) hK'q hK'pc
      (isRelPerfOverFst_baseChangeKernel
        f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht h)
      A hA
  · have hX := isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
    have hp : IsProperHom (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) :=
      isProperHom_snd (isProperHom_snd hf₁)
    have hY := isNoetherianSpace_of_isProperHom _ hX hp
    have hq := isQuasiPerfect_of_isRelativelyPerfect
      _ hX hY hp hK'pc
      (isRelPerfOverSnd_baseChangeKernel
        f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht h)
    exact RelativelyQuasiPerfect.perf_transformOver_obj_of_isQuasiPerfect_snd (pullback.snd f₁ t)
        (pullback.snd f₂ t) hq A hA

/-- **Lemma 6.14** (`lem:induced_dbcoh_perf_preservation_upon_pullback_with_t_affine`).  In
Setup 2.20 (`setup:fm_cube_pullback`: `t : T ⟶ S'` a morphism of Noetherian algebraic spaces,
`f_i : Y_i ⟶ S'` proper and flat) with `t` quasi-affine, let `K ∈ D^-_coh(Y₁ ×_{S'} Y₂)`.  If `K`
is relatively perfect over `Y₁` (resp. over `Y₂`), then `Φ_{L(t')^*K}` maps `D^b_coh` into `D^b_coh`
(resp. `Perf` into `Perf`), and the restricted functor
`D^b_coh(Y₁ ×_{S'} T) ⥤ D^b_coh(Y₂ ×_{S'} T)` (resp. `Perf(Y₁ ×_{S'} T) ⥤ Perf(Y₂ ×_{S'} T)`) is
exact, for the commutation with the shifts that it has from `Φ_{L(t')^*K}`.

Source statement: Consider \Cref{setup:fm_cube_pullback} with $t$ a quasi-affine morphism. Let
$K\in D^-_{\operatorname{coh}}(Y_1 \times_{S} Y_2)$. If $K$ is relatively perfect over $Y_1$ (resp.\
over $Y_2$), then $\Phi_{\mathbf{L} (t^\prime)^\ast K}$ restricts to an exact functor on
$D^b_{\operatorname{coh}}$ (resp.\ on $\operatorname{Perf}$). -/
@[paper GL26 "lem:induced_dbcoh_perf_preservation_upon_pullback_with_t_affine"]
theorem exists_isTriangulated_lift_transformOver_of_isQuasiAffineHom
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : AlgebraicSpace.IsQuasiAffineHom t) {K : D B S hS (pullback f₁ f₂)} (hK : DminusCoh _ K) :
    letI Φ : D B S hS (pullback f₁ t) ⥤ D B S hS (pullback f₂ t) :=
      transformOver (pullback.snd f₁ t) (pullback.snd f₂ t) (baseChangeKernel f₁ f₂ t K)
    letI : Φ.CommShift ℤ := instCommShiftTransformOver _ _ _
    (IsRelPerfOverFst f₁ f₂ K → ∃ h : ∀ A, DbCoh _ A → DbCoh _ (Φ.obj A),
        ((DbCoh _).lift ((DbCoh _).ι ⋙ Φ) fun A ↦ h A.obj A.property).IsTriangulated) ∧
      (IsRelPerfOverSnd f₁ f₂ K → ∃ h : ∀ A, Perf _ A → Perf _ (Φ.obj A),
        ((Perf _).lift ((Perf _).ι ⋙ Φ) fun A ↦ h A.obj A.property).IsTriangulated) := by
  obtain ⟨h₁, h₂⟩ := fibreTransform_preserves_dbCoh_and_perf_of_isQuasiAffineHom f₁ f₂ t hS' hT
    hf₁ hfl₁ hf₂ hfl₂ ht hK
  exact ⟨fun h ↦ ⟨h₁ h, ObjectProperty.isTriangulated_lift _ _ _⟩,
    fun h ↦ ⟨h₂ h, ObjectProperty.isTriangulated_lift _ _ _⟩⟩

end Cube

end FourierMukai.BaseChange
