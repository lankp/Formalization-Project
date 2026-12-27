/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Mates.TorCharts
public import FourierMukai.Mates.ThetaPasting
public import FourierMukai.IntegralTransform.Kernels.Basic
public import FourierMukai.AlgebraicSpace.Supported.CompactGeneration

/-!
# GL26 Lemma 7.20, (1) ⟹ (3): the chart data

Guisado Villalgordo–Lank (GL26), **Lemma 7.20** (`lem:characterize_tor-independence`), (1) ⟹ (3): if
the `^*`-`_*` base change map `θ_□` of a fibered square of quasi-compact quasi-separated algebraic
spaces is invertible, the square is Tor independent. The statement as printed is
`torIndep_of_isIso_theta`. The proof reduces to a fibered square of
affine schemes by étale charts and concludes with Lipman's Lemma 3.10.3.1. The two steps are:

* the reduction steps through pasting: `PullPushData.isIso_theta_left_app_of_two_decompositions`
  (the cube with two decompositions, base change on the side of `Z`),
  `PullPushData.isIso_theta_vert_comp_app` (on the side of `Z'`) and
  `PullPushData.theta_horiz_comp` (on the side of `X`, GL26 Remark `rem:hor_pasting_bc2`), in
  `FourierMukai/Mates/ThetaPasting.lean`; Lemma 7.19 and Stacks 08IR for the étale and flat faces
  (`FourierMukai/Mates/BaseChange.lean`);
* the passage from rings back to spaces: `torIndep_of_affine_chart_diagram`
  (`FourierMukai/Mates/TorCharts.lean`, Stacks 0FXV and 08IQ (4) ⟹ (1)).

Three steps are proved in modules that import this one, and `torIndep_of_isIso_theta_of_chartData`
(`FourierMukai/Mates/EssentiallyDenseCharts.lean`) proves (1) ⟹ (3) from them:

* `Mates.essentialDensity`: **[Lan26c, Proposition 1.4]**, used with Lemma 2.3 (3): for
  `s : Y ⟶ X` separated and étale, every `F ∈ D_qc(Y)` is a retract of `Ls^*E` for some
  `E ∈ D_qc(X)` (namely `E = Rs_*F`: the diagonal of `s` is open and closed, AxiomMath's
  `exists_diagonalComplement_decomposition`, and `Ls^*Rs_*F ≅ Rpr₁_* Lpr₂^*F` by flat base change).
  It is in `FourierMukai/Mates/EssentiallyDense.lean`.
* `Mates.torIndependent_of_thetaIsoAtStructure`: **the affine case** (Lipman, Lemma 3.10.3.1): for
  affine `U₀ → W₀ ← V₀` in the site and the fibered square of the represented spaces, `θ` invertible
  at `𝒪_{U₀}` implies `Tor_i^{Γ(W₀)}(Γ(U₀), Γ(V₀)) = 0` for `i > 0`.  Its proof needs AxiomMath's
  affine dictionary (`AffineQuasicoherentDerivedBaseChange`,
  `AffineQuasicoherentDerivedEquivalence`).
* `Mates.nonempty_chartData`: every fibered square of quasi-compact quasi-separated
  spaces carries charts (`ChartData`: Stacks 03H0, fibre products, base change of étale, surjective
  and separated morphisms, Stacks 03KR).  Non-vacuity: `FourierMukai.Examples.chartData_id_affine`
  (the identity square on an affine represented space).

The three statements are about the data of Lemma 2.13 (`Mates.dqcPullPushData`).

## Main definitions

* `FourierMukai.Mates.structureQc`: `𝒪_X` as an object of `D_qc(X)` (the value of Lemma 2.13 at
  `X`).
* `FourierMukai.Mates.ThetaIsoAtStructure`: the base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* Lq'^*` of
  Lemma 2.13 for a fibered square `sq` is invertible at `𝒪_X` (`X` the source of `p`).
* `FourierMukai.Mates.ChartData`: the charts for Lemma 7.20, (1) ⟹ (3): over a fibered square `sq
  : X' = X ×_Z Z'` of quasi-compact quasi-separated algebraic spaces: an affine étale surjective
  chart `c : W ⟶ Z` (`W = h_{W₀}`); the base changes `PX = X ×_Z W`, `PY = Z' ×_Z W` and `XW = X'
  ×_Z W` with the cube relating them to `sq`; affine étale surjective charts `u : U ⟶ PX`, `v : V
  ⟶ PY` over morphisms `uw : U₀ ⟶ W₀`, `vw : V₀ ⟶ W₀` of affine schemes; and the fibered squares
  `XV = XW ×_{PY} V`, `U' = U ×_{PX} XV`, `U' = U ×_W V` (the last over `u ≫ pW` and `v ≫ qW`,
  which represent `uw` and `vw`).

## Main results

* `FourierMukai.Mates.structureQc_obj`.
* `FourierMukai.Mates.thetaIsoAtStructure_of_isIso`: if `θ_□` is invertible, it is invertible at
  `𝒪_X`.
* `FourierMukai.Mates.isPullback_id_sp`: the identity square on an object of `Sp` is fibered.

## References

* [Lan26c] Proposition 1.4.
* [GL26] Lemma 7.20.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03H0, 03KR, 08IQ, 08IR, 0FXV.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `𝒪_X` as an object of `D_qc(X)` (the value of Lemma 2.13 at `X`). -/
def structureQc (X : Sp B S hS) : dqcPullPushData.obj X :=
  ⟨IntegralTransform.structureObj X.obj, IntegralTransform.Dqc_structureObj X.obj⟩

/-- The object of `D(𝒪_X)` underlying the structure sheaf as an object of `D_qc(X)` is the structure
sheaf `𝒪_X` in degree `0`. -/
lemma structureQc_obj (X : Sp B S hS) :
    (structureQc X).obj = IntegralTransform.structureObj X.obj :=
  rfl

/-- The base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* Lq'^*` of Lemma 2.13 for a fibered square `sq` is
invertible at `𝒪_X` (`X` the source of `p`).  A named predicate, so that the hypothesis of
`Mates.torIndependent_of_thetaIsoAtStructure` and its proof in
`torIndep_of_isIso_theta_of_chartData` (by `thetaIsoAtStructure_of_isIso`) are compared by the
kernel without unfolding `dqcPullPushData`.
-/
def ThetaIsoAtStructure {X' X Z' Z : Sp B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'}
    {q' : X' ⟶ X} (sq : IsPullback q'.hom p'.hom p.hom q.hom) : Prop :=
  IsIso ((dqcPullPushData.theta (commSq_of_isPullback sq)).app
    (structureQc X))

/-- The condition `ThetaIsoAtStructure sq` says that `θ_□` is invertible at `𝒪_X`. -/
theorem thetaIsoAtStructure_iff {X' X Z' Z : Sp B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'}
    {q' : X' ⟶ X} {sq : IsPullback q'.hom p'.hom p.hom q.hom} :
    ThetaIsoAtStructure sq ↔
      IsIso ((dqcPullPushData.theta (commSq_of_isPullback sq)).app (structureQc X)) :=
  Iff.rfl

/-- If `θ_□` is invertible, it is invertible at `𝒪_X`. -/
theorem thetaIsoAtStructure_of_isIso {X' X Z' Z : Sp B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z}
    {p' : X' ⟶ Z'} {q' : X' ⟶ X} (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (h : IsIso (dqcPullPushData.theta (commSq_of_isPullback sq))) :
    ThetaIsoAtStructure sq :=
  NatIso.isIso_app_of_isIso _ _

/-! ### The chart data -/

section Assembly

variable {X' X Z' Z : Sp B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **The charts for Lemma 7.20, (1) ⟹ (3)** over a fibered square `sq : X' = X ×_Z Z'` of
quasi-compact quasi-separated algebraic spaces: an affine étale surjective chart `c : W ⟶ Z`
(`W = h_{W₀}`); the base changes `PX = X ×_Z W`, `PY = Z' ×_Z W` and `XW = X' ×_Z W` with the cube
relating them to `sq`; affine étale surjective charts `u : U ⟶ PX`, `v : V ⟶ PY` over morphisms
`uw : U₀ ⟶ W₀`, `vw : V₀ ⟶ W₀` of affine schemes; and the fibered squares `XV = XW ×_{PY} V`,
`U' = U ×_{PX} XV`, `U' = U ×_W V` (the last over `u ≫ pW` and `v ≫ qW`, which represent `uw` and
`vw`).  All objects are quasi-compact quasi-separated.  Existence:
`Mates.nonempty_chartData` (charts of Stacks 03H0 and the quasi-compactness of fibre
products). -/
structure ChartData (sq : IsPullback q'.hom p'.hom p.hom q.hom) where
  /-- The affine scheme `W₀` of the chart `W = h_{W₀}` of `Z`. -/
  W₀ : BigFppfOver B S hS
  /-- `W₀` is affine. -/
  affW : IsAffine ((BigFppfOver.toScheme B S hS).obj W₀)
  /-- `W` is quasi-compact and quasi-separated. -/
  hW : IsQcqs (Space.representedSpace W₀)
  /-- The chart `c : W ⟶ Z`. -/
  c : (⟨Space.representedSpace W₀, hW⟩ : Sp B S hS) ⟶ Z
  /-- `c` is étale. -/
  c_etale : IsEtale B S hS c.hom.hom
  /-- `c` is surjective. -/
  c_surj : IsSurjective B S hS c.hom.hom
  /-- The base change `PX = X ×_Z W`. -/
  PX : Sp B S hS
  /-- The projection `PX ⟶ X`, the base change of `c` along `p`. -/
  s : PX ⟶ X
  /-- The projection `PX ⟶ W`, the base change of `p` along `c`. -/
  pW : PX ⟶ ⟨Space.representedSpace W₀, hW⟩
  /-- The fibered square `PX = X ×_Z W`. -/
  sqX : IsPullback s.hom pW.hom p.hom c.hom
  /-- `s` is étale. -/
  s_etale : IsEtale B S hS s.hom.hom
  /-- `s` is separated. -/
  s_sep : IsSeparated B S hS s.hom.hom
  /-- The base change `PY = Z' ×_Z W`. -/
  PY : Sp B S hS
  /-- The projection `PY ⟶ Z'`, the base change of `c` along `q`. -/
  t : PY ⟶ Z'
  /-- The projection `PY ⟶ W`, the base change of `q` along `c`. -/
  qW : PY ⟶ ⟨Space.representedSpace W₀, hW⟩
  /-- The fibered square `PY = Z' ×_Z W`. -/
  sqY : IsPullback t.hom qW.hom q.hom c.hom
  /-- `t` is étale. -/
  t_etale : IsEtale B S hS t.hom.hom
  /-- The base change `XW = X' ×_Z W`. -/
  XW : Sp B S hS
  /-- The projection `XW ⟶ X'`. -/
  g₁ : XW ⟶ X'
  /-- The morphism `XW ⟶ PX`, the base change of `q'` along `s`. -/
  g₂ : XW ⟶ PX
  /-- The morphism `XW ⟶ PY`, the base change of `p'` along `t`. -/
  f₀ : XW ⟶ PY
  /-- The fibered square `XW = X' ×_{Z'} PY`. -/
  sq₁ : IsPullback g₁.hom f₀.hom p'.hom t.hom
  /-- The fibered square `XW = PX ×_W PY`. -/
  sqW : IsPullback g₂.hom f₀.hom pW.hom qW.hom
  /-- The face of the cube over `q'` commutes. -/
  cube : g₁ ≫ q' = g₂ ≫ s
  /-- The affine scheme `U₀` of the chart `U = h_{U₀}` of `PX`. -/
  U₀ : BigFppfOver B S hS
  /-- `U₀` is affine. -/
  affU : IsAffine ((BigFppfOver.toScheme B S hS).obj U₀)
  /-- `U` is quasi-compact and quasi-separated. -/
  hU : IsQcqs (Space.representedSpace U₀)
  /-- The morphism `U₀ ⟶ W₀` of affine schemes that represents `u ≫ pW`. -/
  uw : U₀ ⟶ W₀
  /-- The chart `u : U ⟶ PX`. -/
  u : (⟨Space.representedSpace U₀, hU⟩ : Sp B S hS) ⟶ PX
  /-- `u` is étale. -/
  u_etale : IsEtale B S hS u.hom.hom
  /-- `u` is surjective. -/
  u_surj : IsSurjective B S hS u.hom.hom
  /-- The composite `U ⟶ PX ⟶ X` is étale. -/
  us_etale : IsEtale B S hS (u ≫ s).hom.hom
  /-- `u ≫ pW` is represented by `uw`. -/
  hu : (u ≫ pW).hom.hom = yoneda.map uw
  /-- The affine scheme `V₀` of the chart `V = h_{V₀}` of `PY`. -/
  V₀ : BigFppfOver B S hS
  /-- `V₀` is affine. -/
  affV : IsAffine ((BigFppfOver.toScheme B S hS).obj V₀)
  /-- `V` is quasi-compact and quasi-separated. -/
  hV : IsQcqs (Space.representedSpace V₀)
  /-- The morphism `V₀ ⟶ W₀` of affine schemes that represents `v ≫ qW`. -/
  vw : V₀ ⟶ W₀
  /-- The chart `v : V ⟶ PY`. -/
  v : (⟨Space.representedSpace V₀, hV⟩ : Sp B S hS) ⟶ PY
  /-- `v` is étale. -/
  v_etale : IsEtale B S hS v.hom.hom
  /-- `v` is surjective. -/
  v_surj : IsSurjective B S hS v.hom.hom
  /-- The composite `V ⟶ PY ⟶ Z'` is étale. -/
  vt_etale : IsEtale B S hS (v ≫ t).hom.hom
  /-- `v ≫ qW` is represented by `vw`. -/
  hv : (v ≫ qW).hom.hom = yoneda.map vw
  /-- The base change `XV = XW ×_{PY} V`. -/
  XV : Sp B S hS
  /-- The projection `XV ⟶ XW`. -/
  gV : XV ⟶ XW
  /-- The projection `XV ⟶ V`. -/
  pV : XV ⟶ ⟨Space.representedSpace V₀, hV⟩
  /-- The fibered square `XV = XW ×_{PY} V`. -/
  sqV : IsPullback gV.hom pV.hom f₀.hom v.hom
  /-- The fibre product `U' = U ×_{PX} XV`, which is `U ×_W V`. -/
  U' : Sp B S hS
  /-- The projection `U' ⟶ U`. -/
  q₀ : U' ⟶ ⟨Space.representedSpace U₀, hU⟩
  /-- The projection `U' ⟶ XV`. -/
  pU : U' ⟶ XV
  /-- The fibered square `U' = U ×_{PX} XV`. -/
  sqT : IsPullback q₀.hom pU.hom u.hom (gV ≫ g₂).hom
  /-- The fibered square `U' = U ×_W V`. -/
  sqD : IsPullback q₀.hom (pU ≫ pV).hom (u ≫ pW).hom (v ≫ qW).hom

/-- The identity square on an object of `Sp` is fibered. -/
theorem isPullback_id_sp (X : Sp B S hS) :
    IsPullback (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom :=
  IsPullback.id_vert (𝟙 X.obj)

end Assembly

end FourierMukai.Mates
