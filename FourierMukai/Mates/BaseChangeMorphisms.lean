/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Mates.Qcqs
import FourierMukai.Mates.ThetaPasting

/-!
# The three base change morphisms of a square of quasi-compact quasi-separated algebraic spaces

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.2
(`sec:base_change_morphisms`), for the commutative square (`diag:abstract_base_change`)

```
X' --q'--> X
|p'        |p
v          v
Z' --q---> Z
```

of quasi-compact quasi-separated algebraic spaces fixed throughout that section, on `D_qc`.

## Main definitions

* `upperTimesXi`: **Definition 7.14** (`def:lower_star_upper_cross_bc`), the `_*`-`^×` base
  change morphism `ξ_□ : Rq'_* (p')^× ⟶ p^× Rq_*`, the right conjugate of `θ_□`.

## Main results

* `conjugateEquiv_lam_qc`: **Lemma 7.12** (`lem:pseudofunctoriality_isos_are_conjugate`),
  `λ_□` and `ρ_□` are conjugate.
* `thetaLeftMate_eq_theta_qc`: **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`), the
  two descriptions of the `^*`-`_*` base change morphism `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` agree.
* `betaLeftMate_eq_beta_qc`: **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`), for
  invertible `θ_□` the two descriptions of the `^*`-`^×` base change morphism
  `β_□ : L(q')^* p^× ⟶ (p')^× Lq^*` agree.
* `theta_vert_comp_qc`, `upperTimesXi_vert_comp`: **Lemma 7.17** (`lem:base_change_mates_pasting`),
  items (1) (`lem:upper_star_lower_star_pastes_horizontally`) and (2)
  (`lem:lower_star_upper_cross_pastes_horizontally`): `θ` and `ξ` are compatible with horizontal
  pasting.
* `theta_horiz_comp_qc`: **Remark 7.18 (2)** (`rem:hor_pasting_bc2`), `θ` is compatible with
  vertical pasting (Lipman (3.7.2) (ii), Stacks 0E46).

## Implementation notes

The square, the functors and the adjunctions are those of `Mates.dqcPullPushData` (GL26 Lemma 2.13,
`lem:spacey_Lipman_Hashimoto`): the category `Sp` of quasi-compact quasi-separated algebraic spaces,
`X ↦ D_qc(X)`, `Lf^* ⊣ Rf_*`, with the pseudofunctoriality isomorphisms of Stacks 0D6D and 0D6E.
The right adjoint `p^×` of `Rp_*` is `Mates.upperTimes` (Stacks 0E55).  Each result is the instance
at `Mates.dqcPullPushData` of the corresponding result of
`FourierMukai/CategoricalPreliminaries/Mates/BaseChange.lean`, which is proved there along the
paper's route for any adjoint pair of pseudofunctors (the abstract setting of §7.2); the proofs are
recorded in the docstrings of those results.  Mathlib's `CommSq.vert_comp` is GL26's horizontal
pasting (Mathlib's `CommSq` being drawn transposed).

## References

* GL26 §7.2; Lipman, *Notes on derived functors and Grothendieck duality*, (3.6.2), (3.7.2).

## Tags

base change morphism, mates, conjugate natural transformations, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  RelativeFM.BaseChangeMates

namespace RelativeFM.Spaces.Mates

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})}

section Square

variable {X' X Z' Z : Sp B S hS hZ} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **Lemma 7.12** (`lem:pseudofunctoriality_isos_are_conjugate`).  For a commutative square of
quasi-compact quasi-separated algebraic spaces, the pseudofunctoriality isomorphisms
`λ_□ : L(p')^* Lq^* ≅ L(q')^* Lp^*` and `ρ_□ : Rp_* Rq'_* ≅ Rq_* Rp'_*` on `D_qc` are conjugate
with respect to the composite adjunctions `L(q')^* Lp^* ⊣ Rp_* Rq'_*` and
`L(p')^* Lq^* ⊣ Rq_* Rp'_*`. -/
@[paper GL26 "lem:pseudofunctoriality_isos_are_conjugate"]
theorem conjugateEquiv_lam_qc (sq : CommSq p' q' q p) :
    conjugateEquiv
        (((dqcPullPushData hZ).adj p).comp ((dqcPullPushData hZ).adj q'))
        (((dqcPullPushData hZ).adj q).comp ((dqcPullPushData hZ).adj p'))
        ((dqcPullPushData hZ).lam sq).hom =
      ((dqcPullPushData hZ).rho sq).hom :=
  (dqcPullPushData hZ).conjugateEquiv_lam sq

/-- **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`).  For a commutative square of
quasi-compact quasi-separated algebraic spaces, the `^*`-`_*` base change morphism
`θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` on `D_qc` is given by either description, with the same result:
(1) the left mate of `ρ_□` with respect to `L(q')^* ⊣ Rq'_*` and `Lq^* ⊣ Rq_*`
(`PullPushData.thetaLeftMate`); (2) the right mate of `λ_□` with respect to `L(p')^* ⊣ Rp'_*` and
`Lp^* ⊣ Rp_*` (`PullPushData.theta`). -/
@[paper GL26 "def:upper_star_lower_star_bc"]
theorem thetaLeftMate_eq_theta_qc (sq : CommSq p' q' q p) :
    (dqcPullPushData hZ).thetaLeftMate sq = (dqcPullPushData hZ).theta sq :=
  (dqcPullPushData hZ).thetaLeftMate_eq_theta sq

/-- **Definition 7.14** (`def:lower_star_upper_cross_bc`).  For a commutative square of
quasi-compact quasi-separated algebraic spaces, the `_*`-`^×` base change morphism
`ξ_□ : Rq'_* (p')^× ⟶ p^× Rq_*` on `D_qc` is the right conjugate of `θ_□`, with respect to the
composite adjunctions `Lq^* Rp_* ⊣ p^× Rq_*` and `Rp'_* L(q')^* ⊣ Rq'_* (p')^×`. -/
@[paper GL26 "def:lower_star_upper_cross_bc"]
def upperTimesXi (sq : CommSq p' q' q p) :
    upperTimes p' ⋙ (dqcPullPushData hZ).push q' ⟶
      (dqcPullPushData hZ).push q ⋙ upperTimes p :=
  (dqcPullPushData hZ).xi sq (upperTimesAdj p)
    (upperTimesAdj p')

/-- **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`).  For a commutative square of
quasi-compact quasi-separated algebraic spaces with invertible `θ_□`, the `^*`-`^×` base change
morphism `β_□ : L(q')^* p^× ⟶ (p')^× Lq^*` on `D_qc` is given by either description, with the
same result: (1) the right mate of `θ_□⁻¹` with respect to `Rp_* ⊣ p^×` and `Rp'_* ⊣ (p')^×`
(`PullPushData.beta`); (2) the left mate of `ξ_□⁻¹` with respect to `Lq^* ⊣ Rq_*` and
`L(q')^* ⊣ Rq'_*` (`PullPushData.betaLeftMate`). -/
@[paper GL26 "def:upper_star_upper_cross_bc"]
theorem betaLeftMate_eq_beta_qc (sq : CommSq p' q' q p)
    [IsIso ((dqcPullPushData hZ).theta sq)] :
    (dqcPullPushData hZ).betaLeftMate sq (upperTimesAdj p)
        (upperTimesAdj p') =
      (dqcPullPushData hZ).beta sq (upperTimesAdj p)
        (upperTimesAdj p') :=
  (dqcPullPushData hZ).betaLeftMate_eq_beta sq _ _

end Square

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS hZ} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.17 (1)** (`lem:upper_star_lower_star_pastes_horizontally`).  For a horizontal
pasting of two commutative squares of quasi-compact quasi-separated algebraic spaces (top row
`g' : X'' ⟶ X'`, `g : X' ⟶ X`, bottom row `h' : Y'' ⟶ Y'`, `h : Y' ⟶ Y`, vertical maps `f''`,
`f'`, `f`), the `^*`-`_*` base change morphism of the outer rectangle is, under the
pseudofunctoriality isomorphisms `L(h' ≫ h)^* ≅ L(h')^* Lh^*` and `L(g' ≫ g)^* ≅ L(g')^* Lg^*`,
the composite `(θ_l Lg^*) ∘ (L(h')^* θ_r)`.  This is also **Remark 7.18 (1)**
(`rem:hor_pasting_bc1`), first claim: Lipman's (3.7.2)(iii) and Stacks 0E47, proved here by the
calculus of mates (Lemma 7.8).

Source statement (Remark 7.18 (1)): \ref{lem:upper_star_lower_star_pastes_horizontally} is
\cite[(3.7.2) (iii)]{Lipman:2009} and
\cite[\href{https://stacks.math.columbia.edu/tag/0E47}{Tag 0E47}]{StacksProject}, whereas
\ref{lem:lower_star_upper_cross_pastes_horizontally} is claimed without proof at the end of the
proof of \cite[\href{https://stacks.math.columbia.edu/tag/0E5F}{Tag 0E5F}]{StacksProject}. Our
proofs for each claim make an explicit use of theory of mates, materialized in the form of
\Cref{lem:mates_double_cat_iso}. -/
@[paper GL26 "lem:upper_star_lower_star_pastes_horizontally",
  paper GL26 "rem:hor_pasting_bc1" "(Lemma 7.17 (1): Lipman (3.7.2)(iii), Stacks 0E47)"]
theorem theta_vert_comp_qc (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f) :
    (dqcPullPushData hZ).theta (sl.vert_comp sr) =
      whiskerLeft ((dqcPullPushData hZ).push f)
          ((dqcPullPushData hZ).pullComp h' h).hom ≫
        (Functor.associator _ _ _).inv ≫
          whiskerRight ((dqcPullPushData hZ).theta sr)
              ((dqcPullPushData hZ).pull h') ≫
            (Functor.associator _ _ _).hom ≫
              whiskerLeft ((dqcPullPushData hZ).pull g)
                  ((dqcPullPushData hZ).theta sl) ≫
                (Functor.associator _ _ _).inv ≫
                  whiskerRight ((dqcPullPushData hZ).pullComp g' g).inv
                    ((dqcPullPushData hZ).push f'') :=
  (dqcPullPushData hZ).theta_vert_comp sl sr

/-- **Lemma 7.17 (2)** (`lem:lower_star_upper_cross_pastes_horizontally`).  For a horizontal
pasting of two commutative squares of quasi-compact quasi-separated algebraic spaces, the
`_*`-`^×` base change morphism of the outer rectangle is, under the pseudofunctoriality
isomorphisms `R(g' ≫ g)_* ≅ Rg_* Rg'_*` and `R(h' ≫ h)_* ≅ Rh_* Rh'_*`, the composite
`(ξ_r Rh'_*) ∘ (Rg_* ξ_l) : Rg_* Rg'_* (f'')^× ⟶ f^× Rh_* Rh'_*`.  This is also
**Remark 7.18 (1)** (`rem:hor_pasting_bc1`), second claim: the compatibility claimed without
proof at the end of the proof of Stacks 0E5F, proved here by the calculus of mates (Lemma 7.8);
the source statement is quoted at `theta_vert_comp_qc`. -/
@[paper GL26 "lem:lower_star_upper_cross_pastes_horizontally",
  paper GL26 "rem:hor_pasting_bc1" "(Lemma 7.17 (2): claimed in Stacks 0E5F)"]
theorem upperTimesXi_vert_comp (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f) :
    upperTimesXi (sl.vert_comp sr) =
      whiskerLeft (upperTimes f'') ((dqcPullPushData hZ).pushComp g' g).hom
          ≫
        (Functor.associator _ _ _).inv ≫
          whiskerRight (upperTimesXi sl) ((dqcPullPushData hZ).push g)
              ≫
            (Functor.associator _ _ _).hom ≫
              whiskerLeft ((dqcPullPushData hZ).push h')
                  (upperTimesXi sr) ≫
                (Functor.associator _ _ _).inv ≫
                  whiskerRight ((dqcPullPushData hZ).pushComp h' h).inv
                    (upperTimes f) :=
  (dqcPullPushData hZ).xi_vert_comp sl sr _ _ _

end Pasting

/-! ### Pasting in the `p`-direction (GL26's vertical pasting) -/

section PushPasting

variable {X₁' X₁ Z₁' Z₁ Z₂' Z₂ : Sp B S hS hZ} {p'₁ : X₁' ⟶ Z₁'} {q'₁ : X₁' ⟶ X₁}
  {q₁ : Z₁' ⟶ Z₁} {p₁ : X₁ ⟶ Z₁} {p'₂ : Z₁' ⟶ Z₂'} {q₂ : Z₂' ⟶ Z₂} {p₂ : Z₁ ⟶ Z₂}

/-- **Remark 7.18 (2)** (`rem:hor_pasting_bc2`).  For two commutative squares of quasi-compact
quasi-separated algebraic spaces pasted along the direction of `Rp_*` (GL26's vertical pasting:
`s` with `p₁ : X₁ ⟶ Z₁`, `p'₁ : X₁' ⟶ Z₁'` and `t` with `p₂ : Z₁ ⟶ Z₂`, `p'₂ : Z₁' ⟶ Z₂'`), the
`^*`-`_*` base change morphism on `D_qc` of the composite is, under
`R(p₁ ≫ p₂)_* ≅ Rp₂_* Rp₁_*` and `R(p'₁ ≫ p'₂)_* ≅ Rp'₂_* Rp'₁_*`, the composite
`(Rp'₂_* θ_s) ∘ (θ_t Rp₁_*)`: Lipman (3.7.2) (ii), Stacks 0E46.  The instance on `D_qc` of
`PullPushData.theta_horiz_comp`.

Source statement: The analogous statement to
\Cref{lem:upper_star_lower_star_pastes_horizontally} for vertical pasting of fibered squares
holds, see \cite[\href{https://stacks.math.columbia.edu/tag/0E46}{Tag 0E46}]{StacksProject} or
\cite[(3.7.2) (ii)]{Lipman:2009}. -/
@[paper GL26 "rem:hor_pasting_bc2"]
theorem theta_horiz_comp_qc (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂) :
    (dqcPullPushData hZ).theta (s.horiz_comp t) =
      whiskerRight ((dqcPullPushData hZ).pushComp p₁ p₂).hom ((dqcPullPushData hZ).pull q₂) ≫
        TwoSquare.hComp ((dqcPullPushData hZ).theta s) ((dqcPullPushData hZ).theta t) ≫
          whiskerLeft ((dqcPullPushData hZ).pull q'₁)
            ((dqcPullPushData hZ).pushComp p'₁ p'₂).inv :=
  (dqcPullPushData hZ).theta_horiz_comp s t

end PushPasting

end RelativeFM.Spaces.Mates
