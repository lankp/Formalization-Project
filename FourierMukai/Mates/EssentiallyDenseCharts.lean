/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.Adjoints.UpperTimes
import FourierMukai.Mates.BaseChangeMorphisms
import FourierMukai.Mates.EssentiallyDense
import FourierMukai.Mates.EssentiallyDenseAffine

/-!
# GL26 Lemma 7.20, (1) ⟹ (3)

Guisado Villalgordo–Lank (GL26), **Lemma 7.20** (`lem:characterize_tor-independence`),
(1) ⟹ (3): for a fibered square `X' = X ×_Z Z'` of quasi-compact quasi-separated algebraic spaces,
if the `^*`-`_*` base change map `θ_□` is invertible, then `X` and `Z'` are Tor independent over `Z`
(`torIndep_of_isIso_theta`; it applies, `FourierMukai.Examples.torIndep_of_isIso_theta_nonVacuity`).

It is `Mates.torIndep_of_isIso_theta_of_chartData`, proved here from three steps:

* the charts (diagram `eq:cube_affine_reduction` and the two reductions after it),
  `nonempty_chartData`, constructed below;
* Lank 2026c, Proposition 1.4 (`essentialDensity`);
* the affine case, Lipman's Lemma 3.10.3.1 (`Mates.torIndependent_of_thetaIsoAtStructure`).

## Main results

* `spMk`: An object of `Sp` built from an algebraic space and its quasi-compactness and
  quasi-separatedness.
* `isQcqs_pullback`: The fibre product in `AlgebraicSpaces` of two morphisms of `Sp` is
  quasi-compact and quasi-separated (Stacks …
* `spPullback`: The fibre product of two morphisms of `Sp`, as an object of `Sp`.
* `isQcqs_representedSpace`: An affine object of the site represents an object of `Sp`.
* `isSeparated_of_isPullback`: A base change of a separated morphism of algebraic spaces is
  separated (Stacks 03KL (1)): for …
* `exists_chart`: An affine étale surjective chart of an object of `Sp` (Stacks 03H0), as a morphism
  of `Sp`.
* `exists_yoneda_map`: A morphism of `Sp` between represented spaces comes from a morphism of the
  site (Yoneda).
* `nonempty_chartData`: The charts for Lemma 7.20, (1) ⟹ (3)
  (`lem:characterize_tor-independence`).
* `essentialDensity`: Lank 2026c, Proposition 1.4 (used for Lemma 7.20, (1) ⟹ (3)).
* `torIndep_of_isIso_theta`: Lemma 7.20, (1) ⟹ (3)
  (`lem:characterize_tor-independence`).
* `tfae_isIso_theta_isIso_upperTimesXi_torIndep`: Lemma 7.20
  (`lem:characterize_tor-independence`).
* `Mates.torIndep_of_isIso_theta_of_chartData`: Lemma 7.20, (1) ⟹ (3), for a square with
  chart data.
* `Mates.isPullback_and_torIndep_vert_comp`,
  `Mates.isPullback_and_torIndep_and_beta_vert_comp`: Lemma 7.21, with the results of
  `FourierMukai/Mates/BaseChange.lean`; `Mates.isPullback_and_torIndep_vert_comp_id`: it
  applies.
* `isPullback_and_torIndep_vert_comp`: Lemma 7.21 (1) (`lem:tor-independence_pastes`).
* `isPullback_and_torIndep_and_beta_vert_comp`: Lemma 7.21
  (`lem:tor-independence_and_beta_pasting`).
* `isPullback_and_torIndep_vert_comp_id`: Lemma 7.21 applies.

## Construction

1. An affine étale surjective chart `c : W = h_{W₀} ⟶ Z` (Stacks 03H0, `Z` quasi-compact;
   `RelativelyPerfect.exists_affine_etale_chart`).
2. `PX = X ×_Z W`, `PY = Z' ×_Z W`, `XW = X' ×_{Z'} PY`, with `XW = PX ×_W PY` by pasting (Mathlib's
   `IsPullback.paste_horiz`, `IsPullback.of_right`).  Fibre products of quasi-compact
   quasi-separated spaces over a quasi-separated one are quasi-compact quasi-separated
   (`RelativelyQuasiPerfect.pullback_isQcqs`: Stacks 073B).
3. Étale and surjective are stable under base change (AxiomMath's `isEtale_of_isPullback`,
   `isSurjective_of_isPullback`); `c` is separated because `W` is an affine scheme (AxiomMath's
   `isSeparated_of_scheme_isSeparated`), hence so is its base change `s : PX ⟶ X` (Stacks 03KL,
   AxiomMath's `isSeparated_pullback`).
4. Affine étale surjective charts `u : U ⟶ PX`, `v : V ⟶ PY`; `uw`, `vw` are the morphisms of the
   site with `yoneda.map uw = u ≫ pW` (Yoneda).
5. `XV = XW ×_{PY} V`, `U' = U ×_{PX} XV`, and `U' = U ×_W V` by pasting.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Mates

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-- An object of `Sp` built from an algebraic space and its quasi-compactness and
quasi-separatedness. -/
abbrev spMk (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) : Sp B S hS hZ :=
  ⟨X, hqc, hqs⟩

/-- The fibre product in `AlgebraicSpaces` of two morphisms of `Sp` is quasi-compact and
quasi-separated (Stacks 073B, `RelativelyQuasiPerfect.pullback_isQcqs`). -/
theorem isQcqs_pullback {Y₁ Y₂ T : Sp B S hS hZ} (f₁ : Y₁ ⟶ T) (f₂ : Y₂ ⟶ T) :
    IsQcqs hZ (pullback f₁.hom f₂.hom) :=
  RelativelyQuasiPerfect.pullback_isQcqs f₁.hom f₂.hom hZ
    T.property.2 Y₁.property.1 Y₁.property.2 Y₂.property.1
    Y₂.property.2

/-- The fibre product of two morphisms of `Sp`, as an object of `Sp`. -/
abbrev spPullback {Y₁ Y₂ T : Sp B S hS hZ} (f₁ : Y₁ ⟶ T) (f₂ : Y₂ ⟶ T) : Sp B S hS hZ :=
  ⟨pullback f₁.hom f₂.hom, isQcqs_pullback hZ f₁ f₂⟩

/-- An affine object of the site represents an object of `Sp`. -/
theorem isQcqs_representedSpace (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    IsQcqs hZ (Space.representedSpace T₀) :=
  have h := AlgebraicSpace.nonVacuity_affine_univ hZ T₀ hT₀
  ⟨h.1, h.2.1⟩

/-- A base change of a separated morphism of algebraic spaces is separated (Stacks 03KL (1)):
for `sq : P = X ×_Z Y` with `f : X ⟶ Z` separated, the projection `b : P ⟶ Y` is separated
(AxiomMath's `isSeparated_pullback`). -/
theorem isSeparated_of_isPullback {P X Y Z : AlgebraicSpaces B S hS}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback a b f g) (hf : IsSeparated B S hS f.hom) :
    IsSeparated B S hS b.hom := by
  have sq' : IsPullback a.hom b.hom f.hom g.hom := AlgebraicSpaces.isPullback_hom _ _ _ sq
  have hsnd := sq'.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback f.hom g.hom)
  rw [← hsnd]
  exact isSeparated_comp B S hS _ _
    (isSeparated_of_isIso B S hS
      (sq'.isoIsPullback _ _ (IsPullback.of_hasPullback f.hom g.hom)).hom)
    (isSeparated_pullback B S hS f.hom g.hom hf)

/-- An affine étale surjective chart of an object of `Sp` (Stacks 03H0), as a morphism of `Sp`. -/
theorem exists_chart (X : Sp B S hS hZ) :
    ∃ (U₀ : BigFppfOver B S hS) (hU₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj U₀))
      (u : (⟨Space.representedSpace U₀, isQcqs_representedSpace hZ U₀ hU₀⟩ :
        Sp B S hS hZ) ⟶ X),
      IsEtale B S hS u.hom.hom ∧ IsSurjective B S hS u.hom.hom := by
  obtain ⟨U₀, u, hU₀, het, hsurj⟩ := RelativelyPerfect.exists_affine_etale_chart X.obj X.property.1
  exact ⟨U₀, hU₀, ObjectProperty.homMk u, het, hsurj⟩

/-- A morphism of `Sp` between represented spaces comes from a morphism of the site (Yoneda). -/
theorem exists_yoneda_map {U₀ W₀ : BigFppfOver B S hS} {hU : IsQcqs hZ (Space.representedSpace
  U₀)}
    {hW : IsQcqs hZ (Space.representedSpace W₀)}
    (f : (⟨Space.representedSpace U₀, hU⟩ : Sp B S hS hZ) ⟶
      ⟨Space.representedSpace W₀, hW⟩) :
    ∃ uw : U₀ ⟶ W₀, f.hom.hom = yoneda.map uw :=
  ⟨Yoneda.fullyFaithful.preimage f.hom.hom, (Yoneda.fullyFaithful.map_preimage _).symm⟩

/-- **The charts for Lemma 7.20, (1) ⟹ (3)** (`lem:characterize_tor-independence`): every fibered
square of quasi-compact quasi-separated algebraic spaces carries `ChartData` (module docstring). -/
theorem nonempty_chartData :
    ∀ {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}
      (sq : IsPullback q'.hom p'.hom p.hom q.hom), Nonempty (ChartData hZ sq) := by
  intro X' X Z' Z p q p' q' sq
  -- 1. the chart `c : W ⟶ Z`
  obtain ⟨W₀, affW, c, c_etale, c_surj⟩ := exists_chart hZ Z
  have hW := isQcqs_representedSpace hZ W₀ affW
  have c_sep : IsSeparated B S hS c.hom.hom :=
    isSeparated_of_scheme_isSeparated B S hS (inferInstance) c.hom.hom
  -- 2. `PX = X ×_Z W`, `PY = Z' ×_Z W`
  let PX := spPullback hZ p c
  let s : PX ⟶ X := ObjectProperty.homMk (pullback.fst p.hom c.hom)
  let pW : PX ⟶ ⟨Space.representedSpace W₀, hW⟩ :=
    ObjectProperty.homMk (pullback.snd p.hom c.hom)
  have sqX : IsPullback s.hom pW.hom p.hom c.hom := IsPullback.of_hasPullback p.hom c.hom
  let PY := spPullback hZ q c
  let t : PY ⟶ Z' := ObjectProperty.homMk (pullback.fst q.hom c.hom)
  let qW : PY ⟶ ⟨Space.representedSpace W₀, hW⟩ :=
    ObjectProperty.homMk (pullback.snd q.hom c.hom)
  have sqY : IsPullback t.hom qW.hom q.hom c.hom := IsPullback.of_hasPullback q.hom c.hom
  -- `XW = X' ×_{Z'} PY`
  let XW := spPullback hZ p' t
  let g₁ : XW ⟶ X' := ObjectProperty.homMk (pullback.fst p'.hom t.hom)
  let f₀ : XW ⟶ PY := ObjectProperty.homMk (pullback.snd p'.hom t.hom)
  have sq₁ : IsPullback g₁.hom f₀.hom p'.hom t.hom := IsPullback.of_hasPullback p'.hom t.hom
  have hcond : (g₁.hom ≫ q'.hom) ≫ p.hom = (f₀.hom ≫ qW.hom) ≫ c.hom := by
    rw [Category.assoc, sq.w, ← Category.assoc, sq₁.w, Category.assoc, sqY.w, Category.assoc]
  let g₂ : XW ⟶ PX := ObjectProperty.homMk (pullback.lift _ _ hcond)
  have hg₂s : g₂.hom ≫ s.hom = g₁.hom ≫ q'.hom := pullback.lift_fst _ _ _
  have hg₂pW : g₂.hom ≫ pW.hom = f₀.hom ≫ qW.hom := pullback.lift_snd _ _ _
  have cube : g₁ ≫ q' = g₂ ≫ s := ObjectProperty.hom_ext _ hg₂s.symm
  have sqW : IsPullback g₂.hom f₀.hom pW.hom qW.hom := by
    have outer : IsPullback (g₂.hom ≫ s.hom) f₀.hom p.hom (qW.hom ≫ c.hom) := by
      rw [hg₂s, ← sqY.w]
      exact sq₁.paste_horiz sq
    exact IsPullback.of_right outer hg₂pW sqX
  -- 3. étale, surjective, separated
  have s_etale : IsEtale B S hS s.hom.hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sqX.flip c_etale
  have s_sep : IsSeparated B S hS s.hom.hom := isSeparated_of_isPullback sqX.flip c_sep
  have t_etale : IsEtale B S hS t.hom.hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sqY.flip c_etale
  -- 4. the charts `u : U ⟶ PX`, `v : V ⟶ PY`
  obtain ⟨U₀, affU, u, u_etale, u_surj⟩ := exists_chart hZ PX
  obtain ⟨V₀, affV, v, v_etale, v_surj⟩ := exists_chart hZ PY
  obtain ⟨uw, hu⟩ := exists_yoneda_map hZ (u ≫ pW)
  obtain ⟨vw, hv⟩ := exists_yoneda_map hZ (v ≫ qW)
  -- 5. `XV = XW ×_{PY} V`, `U' = U ×_{PX} XV`
  let XV := spPullback hZ f₀ v
  let gV : XV ⟶ XW := ObjectProperty.homMk (pullback.fst f₀.hom v.hom)
  let pV : XV ⟶ _ := ObjectProperty.homMk (pullback.snd f₀.hom v.hom)
  have sqV : IsPullback gV.hom pV.hom f₀.hom v.hom := IsPullback.of_hasPullback f₀.hom v.hom
  let U' := spPullback hZ u (gV ≫ g₂)
  let q₀ : U' ⟶ _ := ObjectProperty.homMk (pullback.fst u.hom (gV ≫ g₂).hom)
  let pU : U' ⟶ XV := ObjectProperty.homMk (pullback.snd u.hom (gV ≫ g₂).hom)
  have sqT : IsPullback q₀.hom pU.hom u.hom (gV ≫ g₂).hom :=
    IsPullback.of_hasPullback u.hom (gV ≫ g₂).hom
  have sqD : IsPullback q₀.hom (pU ≫ pV).hom (u ≫ pW).hom (v ≫ qW).hom :=
    (sqT.flip.paste_horiz (sqV.paste_horiz sqW).flip).flip
  exact ⟨
    { W₀ := W₀, affW := affW, hW := hW, c := c, c_etale := c_etale, c_surj := c_surj,
      PX := PX, s := s, pW := pW, sqX := sqX, s_etale := s_etale, s_sep := s_sep,
      PY := PY, t := t, qW := qW, sqY := sqY, t_etale := t_etale,
      XW := XW, g₁ := g₁, g₂ := g₂, f₀ := f₀, sq₁ := sq₁, sqW := sqW, cube := cube,
      U₀ := U₀, affU := affU, hU := _, uw := uw, u := u, u_etale := u_etale, u_surj := u_surj,
      us_etale := isEtale_comp B S hS u_etale s_etale, hu := hu,
      V₀ := V₀, affV := affV, hV := _, vw := vw, v := v, v_etale := v_etale, v_surj := v_surj,
      vt_etale := isEtale_comp B S hS v_etale t_etale, hv := hv,
      XV := XV, gV := gV, pV := pV, sqV := sqV,
      U' := U', q₀ := q₀, pU := pU, sqT := sqT, sqD := sqD }⟩

end FourierMukai.Mates

/-! ### Lemma 7.20, (1) ⟹ (3), from chart data -/

namespace FourierMukai.Mates

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (hZ : B.Contains (⊤_ Scheme.{u}))

section Assembly

variable {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **Lemma 7.20, (1) ⟹ (3)** (`lem:characterize_tor-independence`), for a fibered square carrying
chart data (`ChartData`, which exists by `Mates.nonempty_chartData`): if the `^*`-`_*`
base change map `θ_□` of functors `D_qc(X) ⥤ D_qc(Z')` is invertible, then `X` and `Z'` are Tor
independent over `Z`.  Proof:

1. base change along `c : W ⟶ Z` by the cube with two decompositions
   (`isIso_theta_left_app_of_two_decompositions`, Lemma 7.19 for the étale faces): `θ_{XW}` is
   invertible at every `Ls^*E`;
2. Prop 1.4 and Lemma 2.3 (3) (retracts): `θ_{XW}` is invertible;
3. base change along `v : V ⟶ PY` (Lemma 7.17, Lemma 7.19);
4. base change along `u : U ⟶ PX` (Remark `rem:hor_pasting_bc2`, `isIso_theta_horiz_comp`, with
   Stacks 08IR for the flat `u`);
5. the affine case on `U ×_W V`, then Stacks 0FXV and 08IQ (4) ⟹ (1)
   (`torIndep_of_affine_chart_diagram`).

The proof uses 08F4, 08FA (1), 08IR, 0D6D, "flat ⟹ Tor independent" and its symmetry. -/
theorem torIndep_of_isIso_theta_of_chartData
    (sq : IsPullback q'.hom p'.hom p.hom q.hom) (cd : ChartData hZ sq)
    (hθ : IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback sq))) :
    TorIndep p.hom q.hom := by
  have hED := @essentialDensity B S hS hZ
  have hL := @FourierMukai.Mates.torIndependent_of_thetaIsoAtStructure _ S hS hZ
  have := cd.affW
  have := cd.affU
  have := cd.affV
  -- 1. the cube
  have hθW : ∀ E : (dqcPullPushData hZ).obj X,
      IsIso (((dqcPullPushData hZ).theta (commSq_of_isPullback cd.sqW)).app
        (((dqcPullPushData hZ).pull cd.s).obj E)) := fun E =>
    (dqcPullPushData hZ).isIso_theta_left_app_of_two_decompositions
      (commSq_of_isPullback cd.sq₁)
      (commSq_of_isPullback sq) (commSq_of_isPullback cd.sqW) (commSq_of_isPullback cd.sqX)
      cd.cube (ObjectProperty.hom_ext _ cd.sqY.w) E inferInstance
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _
        (isIso_theta_of_isEtale cd.sq₁ cd.t_etale) _)
      (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _
        (isIso_theta_of_isEtale cd.sqX cd.c_etale) _)
  -- 2. Prop 1.4
  have hθW' : IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback cd.sqW)) :=
    (dqcPullPushData hZ).isIso_of_isIso_app_pull_of_retract cd.s _ hθW
      (hED cd.s cd.s_etale cd.s_sep)
  -- 3. base change along `v`
  have hθV : IsIso ((dqcPullPushData hZ).theta ((commSq_of_isPullback cd.sqV).vert_comp
      (commSq_of_isPullback cd.sqW))) := by
    have hl := isIso_theta_of_isEtale cd.sqV cd.v_etale
    have : ∀ F, IsIso (((dqcPullPushData hZ).theta ((commSq_of_isPullback
        cd.sqV).vert_comp
        (commSq_of_isPullback cd.sqW))).app F) := fun F =>
      (dqcPullPushData hZ).isIso_theta_vert_comp_app (commSq_of_isPullback cd.sqV)
        (commSq_of_isPullback cd.sqW) F
        inferInstance inferInstance
    exact NatIso.isIso_of_isIso_app _
  -- 4. base change along `u`
  have hθT : IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback cd.sqT)) :=
    isIso_theta_of_torIndep cd.sqT
      (Space.torIndependent_of_isFlat_left cd.u.hom (cd.gV ≫ cd.g₂).hom
        (isFlat_of_isEtale B S hS cd.u_etale))
  have hθD := (dqcPullPushData hZ).isIso_theta_horiz_comp (commSq_of_isPullback cd.sqT)
    ((commSq_of_isPullback cd.sqV).vert_comp (commSq_of_isPullback cd.sqW))
  -- 5. the affine case
  have hD₀ : IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback cd.sqD)) := hθD
  have hD := thetaIsoAtStructure_of_isIso hZ cd.sqD hD₀
  have hring := hL cd.uw cd.vw cd.hU cd.hV cd.hW (cd.u ≫ cd.pW) (cd.v ≫ cd.qW) cd.hu cd.hv
    (cd.pU ≫ cd.pV) cd.q₀ cd.sqD hD
  exact torIndep_of_affine_chart_diagram p.hom q.hom cd.c.hom.hom (cd.u ≫ cd.s).hom.hom cd.uw
    (cd.v ≫ cd.t).hom.hom cd.vw cd.s.hom cd.pW.hom.hom cd.t.hom cd.qW.hom.hom cd.u.hom.hom
    cd.v.hom.hom (AlgebraicSpaces.isPullback_hom B S hS cd.sqX)
    (AlgebraicSpaces.isPullback_hom B S hS cd.sqY) rfl cd.hu rfl cd.hv cd.c_etale cd.c_surj
    cd.us_etale cd.vt_etale cd.u_etale cd.u_surj cd.v_etale cd.v_surj hring

end Assembly

end FourierMukai.Mates

namespace FourierMukai.Mates

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable (hZ : B.Contains (⊤_ Scheme.{u}))

section Square

variable {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **Lemma 7.20, (1) ⟹ (3)** (`lem:characterize_tor-independence`): for a fibered square
`X' = X ×_Z Z'` of quasi-compact quasi-separated algebraic spaces, if the `^*`-`_*` base change map
`θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of functors `D_qc(X) ⥤ D_qc(Z')` is an isomorphism, then `X` and
`Z'` are Tor independent over `Z` (`Mates.torIndep_of_isIso_theta_of_chartData` with charts,
Lank 2026c Prop 1.4 and the affine case).

The source statement is quoted at `tfae_isIso_theta_isIso_upperTimesXi_torIndep`. -/
@[paper GL26 "lem:characterize_tor-independence" "(1) ⇒ (3)"]
theorem torIndep_of_isIso_theta (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hθ : IsIso ((dqcPullPushData hZ).theta
      (commSq_of_isPullback sq))) :
    TorIndep p.hom q.hom :=
  torIndep_of_isIso_theta_of_chartData hZ
    sq (nonempty_chartData hZ sq).some hθ

/-- **Lemma 7.20** (`lem:characterize_tor-independence`).  For a fibered square of quasi-compact
quasi-separated algebraic spaces, the following are equivalent: (1) the `^*`-`_*` base change
morphism `θ_□` is an isomorphism; (2) the `_*`-`^×` base change morphism `ξ_□` (`Mates.xiQc`,
Definition 7.14) is an isomorphism; (3) the square is Tor independent.
(1) ⇔ (2): `Mates.isIso_theta_iff_isIso_upperTimesXi`; (1) ⇒ (3):
`torIndep_of_isIso_theta`; (3) ⇒ (1): `isIso_theta_of_torIndep`.

Source statement: Assume \eqref{diag:abstract_base_change} is fibered. The following are equivalent:
(1) The morphism $\vartheta_\square$ of \eqref{eq:upper_star_lower_star} is an isomorphism. (2) The
morphism $\xi_\square$ of \eqref{eq:lower_star_upper_cross} is an isomorphism. (3) The square
\eqref{diag:abstract_base_change} is tor-independent. -/
@[paper GL26 "lem:characterize_tor-independence"]
theorem tfae_isIso_theta_isIso_upperTimesXi_torIndep
    (sq : IsPullback q'.hom p'.hom p.hom q.hom) :
    List.TFAE
      [IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback
          sq)),
        IsIso (xiQc
          (commSq_of_isPullback sq)),
        TorIndep p.hom q.hom] := by
  tfae_have 1 ↔ 2 := FourierMukai.Mates.isIso_theta_iff_isIso_upperTimesXi (commSq_of_isPullback sq)
  tfae_have 1 → 3 := torIndep_of_isIso_theta hZ sq
  tfae_have 3 → 1 := isIso_theta_of_torIndep sq
  tfae_finish

end Square

end FourierMukai.Mates

/-! ### Lemma 7.21 -/

namespace FourierMukai.Mates

open CategoryTheory.Functor

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {hZ : B.Contains (⊤_ Scheme.{u})}

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS hZ} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.21 (1)** (`lem:tor-independence_pastes`): if the two squares of
```
X'' --g'--> X' --g--> X
 |f''        |f'       |f
 v           v         v
Y'' --h'--> Y' --h--> Y
```
are fibered and Tor independent, the outer rectangle is fibered and Tor independent.  Proof: `θ_l`
and `θ_r` are invertible (Lemma 7.20, (3) ⟹ (1)), hence so is `θ_rect`, the pasting of `θ_l` and
`θ_r` (Lemma 7.17 (1), `PullPushData.isIso_theta_vert_comp`), and the rectangle is Tor independent
by Lemma 7.20, (1) ⟹ (3) (`Mates.torIndep_of_isIso_theta`).  The proof uses
08F4, 08FA (1), 08IR, 0D6D.

Source statement: More precisely, consider a commutative diagram of quasi-compact quasi-separated
algebraic spaces \begin{equation} \begin{tikzcd} X^{\prime\prime} \arrow[r,"{g^\prime}"]
\arrow[d,"{f^{\prime\prime}}"'] & X^\prime \arrow[r,"g"] \arrow[d,"{f^\prime}"'] & X \arrow[d,"f"]
\\ Y^{\prime\prime} \arrow[r,"{h^\prime}"'] & Y^\prime \arrow[r,"h"'] & Y \end{tikzcd}
\end{equation} in which the two squares are fibered and tor-independent. Then: (1) The outer
rectangle is fibered and tor-independent. -/
@[paper GL26 "lem:tor-independence_pastes"]
theorem isPullback_and_torIndep_vert_comp
    (sl : IsPullback g'.hom f''.hom f'.hom h'.hom) (sr : IsPullback g.hom f'.hom f.hom h.hom)
    (hl : TorIndep f'.hom h'.hom) (hr : TorIndep f.hom h.hom) :
    IsPullback (g' ≫ g).hom f''.hom f.hom (h' ≫ h).hom ∧ TorIndep f.hom (h' ≫ h).hom := by
  have := isIso_theta_of_torIndep sl hl
  have := isIso_theta_of_torIndep sr hr
  have hrect := (dqcPullPushData hZ).isIso_theta_vert_comp (commSq_of_isPullback sl)
    (commSq_of_isPullback sr)
  exact ⟨sl.paste_horiz sr,
    FourierMukai.Mates.torIndep_of_isIso_theta hZ (p := f)
      (q := h' ≫ h) (p' := f'') (q' := g' ≫ g) (sl.paste_horiz sr) hrect⟩

/-- **Lemma 7.21** (`lem:tor-independence_and_beta_pasting`): for a commutative diagram of
quasi-compact quasi-separated algebraic spaces
```
X'' --g'--> X' --g--> X
 |f''        |f'       |f
 v           v         v
Y'' --h'--> Y' --h--> Y
```
whose two squares are fibered and Tor independent,

1. the outer rectangle is fibered and Tor independent;
2. the three `^*`-`_*` base change maps `θ_l`, `θ_r`, `θ_rect` are invertible (so that the
   `^*`-`^×` base change maps `β` of Lemma-Definition 7.15 are defined) and
   `β_rect = (β_l Lh^*) ∘ (L(g')^* β_r)` under the pseudofunctorial identifications
   `L(g' ≫ g)^* ≅ L(g')^* Lg^*`, `L(h' ≫ h)^* ≅ L(h')^* Lh^*`.

The proof uses 08F4, 08FA (1), 0E55, 08IR, 0D6D; Lemma 7.20, (1) ⟹ (3).

Source statement: The formation of the base change morphism of \Cref{def:upper_star_upper_cross_bc}
is compatible with horizontal pasting of fibered squares. More precisely, consider a commutative
diagram of quasi-compact quasi-separated algebraic spaces \begin{equation} \begin{tikzcd}
X^{\prime\prime} \arrow[r,"{g^\prime}"] \arrow[d,"{f^{\prime\prime}}"'] & X^\prime \arrow[r,"g"]
\arrow[d,"{f^\prime}"'] & X \arrow[d,"f"] \\ Y^{\prime\prime} \arrow[r,"{h^\prime}"'] & Y^\prime
\arrow[r,"h"'] & Y \end{tikzcd} \end{equation} in which the two squares are fibered and
tor-independent. Then: (1) The outer rectangle is fibered and tor-independent. (2) Let
\begin{displaymath} \beta_{l}\colon \mathbf{L}(g^\prime)^\ast (f^\prime)^\times \to
(f^{\prime\prime})^\times \mathbf{L}(h^\prime)^\ast, \qquad \beta_{r}\colon \mathbf{L}g^\ast
f^\times \to (f^\prime)^\times\mathbf{L}h^\ast, \end{displaymath} be the base change morphisms
\eqref{eq:base_change_mate_formula} (same as
\cite[\href{https://stacks.math.columbia.edu/tag/0E5D}{Tag 0E5D}]{StacksProject}) for the left and
right squares of \eqref{eq:horizontal_cart_rect_beta}. Then, under the canonical pseudofunctorial
identifications, the $^\ast$-$^\times$ base change morphism for the outer rectangle of
\eqref{eq:horizontal_cart_rect_beta} is the composite \begin{equation} \mathbf{L}(g^\prime)^\ast
\mathbf{L}g^\ast f^\times \xrightarrow{ \mathbf{L}(g^\prime)^\ast \beta_{r}}
\mathbf{L}(g^\prime)^\ast (f^\prime)^\times \mathbf{L}h^\ast \xrightarrow{ \beta_{l}
\mathbf{L}h^\ast} (f^{\prime\prime})^\times \mathbf{L}(h^\prime)^\ast \mathbf{L}h^\ast.
\end{equation} -/
@[paper GL26 "lem:tor-independence_and_beta_pasting"]
theorem isPullback_and_torIndep_and_beta_vert_comp
    (sl : IsPullback g'.hom f''.hom f'.hom h'.hom) (sr : IsPullback g.hom f'.hom f.hom h.hom)
    (hl : TorIndep f'.hom h'.hom) (hr : TorIndep f.hom h.hom) :
    (IsPullback (g' ≫ g).hom f''.hom f.hom (h' ≫ h).hom ∧ TorIndep f.hom (h' ≫ h).hom) ∧
      ∃ (_ : IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback sl)))
        (_ : IsIso ((dqcPullPushData hZ).theta (commSq_of_isPullback sr)))
        (_ : IsIso ((dqcPullPushData hZ).theta
          ((commSq_of_isPullback sl).vert_comp (commSq_of_isPullback sr)))),
        (dqcPullPushData hZ).beta
            ((commSq_of_isPullback sl).vert_comp (commSq_of_isPullback sr))
            (upperTimesAdj f) (upperTimesAdj f'') =
          whiskerLeft (upperTimes f)
              ((dqcPullPushData hZ).pullComp g' g).hom ≫
            (Functor.associator _ _ _).inv ≫
            whiskerRight ((dqcPullPushData hZ).beta (commSq_of_isPullback sr)
              (upperTimesAdj f) (upperTimesAdj f'))
              ((dqcPullPushData hZ).pull g') ≫
            (Functor.associator _ _ _).hom ≫
            whiskerLeft ((dqcPullPushData hZ).pull h)
              ((dqcPullPushData hZ).beta (commSq_of_isPullback sl)
                (upperTimesAdj f') (upperTimesAdj f'')) ≫
            (Functor.associator _ _ _).inv ≫
            whiskerRight ((dqcPullPushData hZ).pullComp h' h).inv
              (upperTimes f'') := by
  have h1 := isPullback_and_torIndep_vert_comp sl sr hl hr
  have hl' := isIso_theta_of_torIndep sl hl
  have hr' := isIso_theta_of_torIndep sr hr
  have hrect : IsIso ((dqcPullPushData hZ).theta
      ((commSq_of_isPullback sl).vert_comp (commSq_of_isPullback sr))) :=
    (dqcPullPushData hZ).isIso_theta_vert_comp (commSq_of_isPullback sl)
      (commSq_of_isPullback sr)
  exact ⟨h1, hl', hr', hrect,
    beta_vert_comp_qc (commSq_of_isPullback sl) (commSq_of_isPullback sr)⟩

end Pasting

variable (X : Sp B S hS hZ)

/-- **Lemma 7.21 applies**: the pasting of two identity squares on any object of `Sp`; the outer
rectangle is fibered and Tor independent. -/
theorem isPullback_and_torIndep_vert_comp_id :
    IsPullback ((𝟙 X : X ⟶ X) ≫ 𝟙 X).hom (𝟙 X : X ⟶ X).hom (𝟙 X : X ⟶ X).hom
        ((𝟙 X : X ⟶ X) ≫ 𝟙 X).hom ∧
      TorIndep (𝟙 X : X ⟶ X).hom ((𝟙 X : X ⟶ X) ≫ 𝟙 X).hom :=
  (isPullback_and_torIndep_and_beta_vert_comp (isPullback_id X)
      (isPullback_id X)
    (torIndep_id X) (torIndep_id X)).1

end FourierMukai.Mates
