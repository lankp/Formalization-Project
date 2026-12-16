/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.CategoricalPreliminaries.Mates.BaseChange
import FourierMukai.Mates.ThetaPasting

/-!
# GL26 Lemma 7.21 (2), abstractly: the `^*`-`^×` base change map of a horizontal pasting

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.2,
**Lemma 7.21 (2)** (`lem:upper_star_upper_cross_pastes_horizontally`, part of
`lem:tor-independence_and_beta_pasting`), in the abstract setting
`RelativeFM.BaseChangeMates.PullPushData` of
`FourierMukai/CategoricalPreliminaries/Mates/BaseChange.lean` (a category of spaces, pseudofunctors
`L(-)^*`, `R(-)_*`, adjunctions `Lf^* ⊣ Rf_*`): for two commutative squares pasted horizontally,
with right adjoints `f^×`, `(f')^×`, `(f'')^×` of the three `R(-)_*` and with invertible `^*`-`_*`
base change maps `θ_l`, `θ_r`,

* `θ_rect` is invertible (`isIso_theta_vert_comp`, from Lemma 7.17 (1)), and
* `β_rect = (β_l Lh^*) ∘ (L(g')^* β_r)` under `L(g' ≫ g)^* ≅ L(g')^* Lg^*` and
  `L(h' ≫ h)^* ≅ L(h')^* Lh^*` (`beta_vert_comp`).

Proof: the paper's first proof.  By Lemma-Definition 7.15 (1), `β` is the right mate of `θ⁻¹` with
respect to `Rf_* ⊣ f^×`; by Lemma 7.17 (1), `θ_rect⁻¹` is the pasting of `θ_r⁻¹` and `θ_l⁻¹`; and
mates commute with pasting (the part of Lemma 7.8 used: Mathlib's `mateEquiv_vcomp`, together with
`mateEquiv_whisker`).

The analogue for vertical pasting, **Remark 7.22 (2)** (`rem:hor_pasting_beta2`, Stacks 0E5E), in
the same setting: for squares `s`, `t` composed along `p₁ ≫ p₂` and `p'₁ ≫ p'₂`, with right
adjoints of the four `R(-)_*` and of the two composites, `β` of the composite is the pasting of
`β_t` and `β_s` under `(p₁ ≫ p₂)^× ≅ p₁^× p₂^×`, the conjugate of `R(p₁ ≫ p₂)_* ≅ Rp₂_* Rp₁_*`
(`beta_horiz_comp`).  Proof: Mathlib's `mateEquiv_hcomp` (mates of composite adjunctions), with
`conjugateEquiv_mateEquiv_vcomp` and `mateEquiv_conjugateEquiv_vcomp` for the composition
isomorphisms, and Remark 7.18 (2) inverted (`inv_theta_horiz_comp`).

Nothing is assumed.  The geometric form of Lemma 7.21 (2), for `D_qc` of quasi-compact
quasi-separated algebraic spaces, is in `FourierMukai/Mates/BaseChange.lean`.

## Non-vacuity

The constant `PullPushData` (`constPullPushData`) has invertible `θ` for every square and right
adjoints `𝟭`; `beta_vert_comp_const` applies the lemma to it.
-/

noncomputable section

namespace RelativeFM.BaseChangeMates.PullPushData

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)

variable {X'' X' X Y'' Y' Y : S} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'} {h : Y' ⟶ Y}
  {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- The `^*`-`_*` base change map of a horizontal pasting of two squares with invertible base
change maps is invertible (Lemma 7.17 (1), `lem:upper_star_lower_star_pastes_horizontally`). -/
lemma isIso_theta_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    [IsIso (P.theta sl)] [IsIso (P.theta sr)] : IsIso (P.theta (sl.vert_comp sr)) := by
  rw [P.theta_vert_comp sl sr]
  infer_instance

/-- The inverse of the base change map of a horizontal pasting is the pasting of the inverses
(Lemma 7.17 (1), inverted). -/
lemma inv_theta_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    [IsIso (P.theta sl)] [IsIso (P.theta sr)] [IsIso (P.theta (sl.vert_comp sr))] :
    inv (P.theta (sl.vert_comp sr)) =
      whiskerRight (P.pullComp g' g).hom (P.push f'') ≫
        (TwoSquare.hComp (inv (P.theta sr)) (inv (P.theta sl)) :
          (P.pull g ⋙ P.pull g') ⋙ P.push f'' ⟶ P.push f ⋙ (P.pull h ⋙ P.pull h')) ≫
          whiskerLeft (P.push f) (P.pullComp h' h).inv := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [P.theta_vert_comp sl sr]
  ext x
  simp [TwoSquare.hComp, ← Functor.map_comp_assoc]

variable {Cf : P.obj Y ⥤ P.obj X} {Cf' : P.obj Y' ⥤ P.obj X'} {Cf'' : P.obj Y'' ⥤ P.obj X''}

/-- **Lemma 7.21 (2)** (`lem:upper_star_upper_cross_pastes_horizontally`), abstractly.  For the
diagram with top row `g' : X'' ⟶ X'`, `g : X' ⟶ X`, bottom row `h' : Y'' ⟶ Y'`, `h : Y' ⟶ Y` and
vertical maps `f''`, `f'`, `f` (two commutative squares `sl`, `sr`, outer rectangle
`sl.vert_comp sr`), right adjoints `Rf_* ⊣ f^×`, `Rf'_* ⊣ (f')^×`, `Rf''_* ⊣ (f'')^×`, and
invertible `θ_l`, `θ_r`: the `^*`-`^×` base change map of the rectangle is, under
`L(g' ≫ g)^* ≅ L(g')^* Lg^*` and `L(h' ≫ h)^* ≅ L(h')^* Lh^*`, the composite
`(β_l Lh^*) ∘ (L(g')^* β_r)` (GL26 (7.x), `eq:upper_star_upper_cross_hor_paste`).

Proof (the paper's first proof): `β` is the right mate of `θ⁻¹` (Lemma-Definition 7.15 (1)),
`θ_rect⁻¹` is the pasting of `θ_r⁻¹` and `θ_l⁻¹` (Lemma 7.17 (1)), and mates commute with
pasting (Mathlib's `mateEquiv_vcomp`, the part of Lemma 7.8 used). -/
theorem beta_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    (cf : P.push f ⊣ Cf) (cf' : P.push f' ⊣ Cf') (cf'' : P.push f'' ⊣ Cf'')
    [IsIso (P.theta sl)] [IsIso (P.theta sr)] [IsIso (P.theta (sl.vert_comp sr))] :
    P.beta (sl.vert_comp sr) cf cf'' =
      whiskerLeft Cf (P.pullComp g' g).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (P.beta sr cf cf') (P.pull g') ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (P.pull h) (P.beta sl cf' cf'') ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (P.pullComp h' h).inv Cf'' := by
  have hV := mateEquiv_vcomp cf cf' cf'' (inv (P.theta sr)) (inv (P.theta sl))
  unfold beta
  rw [P.inv_theta_vert_comp sl sr, mateEquiv_whisker]
  change _ ≫ ((mateEquiv cf cf'' (TwoSquare.hComp (inv (P.theta sr)) (inv (P.theta sl))) :
    TwoSquare _ _ _ _) : Cf ⋙ (P.pull g ⋙ P.pull g') ⟶ (P.pull h ⋙ P.pull h') ⋙ Cf'') ≫ _ = _
  rw [hV]
  ext x
  simp [TwoSquare.vComp]

section PushPasting

variable {X₁' X₁ Z₁' Z₁ Z₂' Z₂ : S} {p'₁ : X₁' ⟶ Z₁'} {q'₁ : X₁' ⟶ X₁} {q₁ : Z₁' ⟶ Z₁}
  {p₁ : X₁ ⟶ Z₁} {p'₂ : Z₁' ⟶ Z₂'} {q₂ : Z₂' ⟶ Z₂} {p₂ : Z₁ ⟶ Z₂}

/-- The inverse of the base change map of a pasting in the `p`-direction is the pasting of the
inverses, up to the composition isomorphisms of `R(-)_*` (Remark 7.18 (2), inverted). -/
lemma inv_theta_horiz_comp (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂)
    [IsIso (P.theta s)] [IsIso (P.theta t)] [IsIso (P.theta (s.horiz_comp t))] :
    inv (P.theta (s.horiz_comp t)) =
      (TwoSquare.whiskerRight
        (TwoSquare.vComp
          (inv (P.theta s) : TwoSquare (P.pull q'₁) (P.push p₁) (P.push p'₁) (P.pull q₁))
          (inv (P.theta t) : TwoSquare (P.pull q₁) (P.push p₂) (P.push p'₂) (P.pull q₂)))
        (P.pushComp p'₁ p'₂).hom).whiskerLeft (P.pushComp p₁ p₂).inv := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [P.theta_horiz_comp s t]
  ext x
  simp [TwoSquare.hComp, TwoSquare.vComp]

variable {Cp₁ : P.obj Z₁ ⥤ P.obj X₁} {Cp₂ : P.obj Z₂ ⥤ P.obj Z₁}
  {Cp'₁ : P.obj Z₁' ⥤ P.obj X₁'} {Cp'₂ : P.obj Z₂' ⥤ P.obj Z₁'}
  {Cpp : P.obj Z₂ ⥤ P.obj X₁} {Cpp' : P.obj Z₂' ⥤ P.obj X₁'}

/-- **Remark 7.22 (2)** (`rem:hor_pasting_beta2`), abstractly: the analogue of Lemma 7.21 (2) for
vertical pasting.  For squares `s` (`X₁' ⟶ X₁` over `Z₁' ⟶ Z₁`) and `t` (`Z₁' ⟶ Z₁` over
`Z₂' ⟶ Z₂`) with invertible `θ_s`, `θ_t`, `θ_{s ⊞ t}`, composed along `p₁ ≫ p₂` and `p'₁ ≫ p'₂`,
and right adjoints `Rp₁_* ⊣ p₁^×`, `Rp₂_* ⊣ p₂^×`, `Rp'₁_* ⊣ (p'₁)^×`, `Rp'₂_* ⊣ (p'₂)^×`,
`R(p₁ ≫ p₂)_* ⊣ (p₁ ≫ p₂)^×`, `R(p'₁ ≫ p'₂)_* ⊣ (p'₁ ≫ p'₂)^×`: under
`(p₁ ≫ p₂)^× ≅ p₁^× p₂^×` and `(p'₁ ≫ p'₂)^× ≅ (p'₁)^× (p'₂)^×`, the conjugates of
`R(p₁ ≫ p₂)_* ≅ Rp₂_* Rp₁_*` and `R(p'₁ ≫ p'₂)_* ≅ Rp'₂_* Rp'₁_*`, the `^*`-`^×` base change map of
the composite is the pasting `((p'₁)^× β_t) ∘ (β_s p₂^×)` of the two.  The geometric statement
is this one for `D_qc` of quasi-compact quasi-separated algebraic spaces.

Source statement: The analogous statement to \Cref{lem:upper_star_upper_cross_pastes_horizontally}
for vertical pasting of fibered squares holds
\cite[\href{https://stacks.math.columbia.edu/tag/0E5E}{Tag 0E5E}]{StacksProject}. -/
@[paper GL26 "rem:hor_pasting_beta2" "abstract setting"]
theorem beta_horiz_comp (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂)
    (cp₁ : P.push p₁ ⊣ Cp₁) (cp₂ : P.push p₂ ⊣ Cp₂) (cp'₁ : P.push p'₁ ⊣ Cp'₁)
    (cp'₂ : P.push p'₂ ⊣ Cp'₂) (cpp : P.push (p₁ ≫ p₂) ⊣ Cpp)
    (cpp' : P.push (p'₁ ≫ p'₂) ⊣ Cpp')
    [IsIso (P.theta s)] [IsIso (P.theta t)] [IsIso (P.theta (s.horiz_comp t))] :
    P.beta (s.horiz_comp t) cpp cpp' =
      whiskerRight (conjugateIsoEquiv (cp₁.comp cp₂) cpp (P.pushComp p₁ p₂)).inv (P.pull q'₁) ≫
        TwoSquare.hComp (P.beta t cp₂ cp'₂) (P.beta s cp₁ cp'₁) ≫
          whiskerLeft (P.pull q₂)
            (conjugateIsoEquiv (cp'₁.comp cp'₂) cpp' (P.pushComp p'₁ p'₂)).hom := by
  unfold beta
  rw [P.inv_theta_horiz_comp s t, conjugateEquiv_mateEquiv_vcomp cpp (cp₁.comp cp₂) cpp',
    mateEquiv_conjugateEquiv_vcomp (cp₁.comp cp₂) (cp'₁.comp cp'₂) cpp', mateEquiv_hcomp]
  ext x
  simp

end PushPasting

end RelativeFM.BaseChangeMates.PullPushData

namespace RelativeFM.BaseChangeMates

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁

/-- **Non-vacuity of Lemma 7.21 (2)**: in the constant `PullPushData` every `θ` is invertible and
`𝟭 ⊣ 𝟭` is a right adjoint of every `Rf_*`, so the lemma applies to every pair of composable
commutative squares. -/
theorem beta_vert_comp_const (S : Type u) [Category.{v} S] (C : Type u₁) [Category.{v₁} C]
    {X'' X' X Y'' Y' Y : S} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'} {h : Y' ⟶ Y}
    {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y} (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) :
    (constPullPushData S C).beta (sl.vert_comp sr) (Adjunction.id (C := C))
        (Adjunction.id (C := C)) =
      whiskerLeft (𝟭 C) ((constPullPushData S C).pullComp g' g).hom ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight ((constPullPushData S C).beta (p := f) (q := h) (p' := f') (q' := g) sr
            (Adjunction.id (C := C)) (Adjunction.id (C := C)))
          ((constPullPushData S C).pull g') ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft ((constPullPushData S C).pull h)
            ((constPullPushData S C).beta (p := f') (q := h') (p' := f'') (q' := g') sl
              (Adjunction.id (C := C)) (Adjunction.id (C := C))) ≫
            (Functor.associator _ _ _).inv ≫
            whiskerRight ((constPullPushData S C).pullComp h' h).inv (𝟭 C) :=
  (constPullPushData S C).beta_vert_comp sl sr Adjunction.id Adjunction.id Adjunction.id

end RelativeFM.BaseChangeMates
