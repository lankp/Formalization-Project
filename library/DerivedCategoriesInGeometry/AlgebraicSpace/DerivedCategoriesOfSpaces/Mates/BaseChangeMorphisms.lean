/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Qcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.ThetaPasting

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

The morphisms are defined in
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Defs.lean`.

## Main results

* `lamQc_eq`, `rhoQc_eq`, `thetaQc_eq`, `xiQc_eq`, `betaQc_eq`: the morphisms are those of the
  abstract setting for `dqcPullPushData`.
* `conjugateEquiv_lam_qc`: **Lemma 7.12** (`lem:pseudofunctoriality_isos_are_conjugate`),
  `λ_□` and `ρ_□` are conjugate.
* `thetaLeftMate_eq_theta_qc`: **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`), the
  two descriptions of the `^*`-`_*` base change morphism `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` agree.
* `betaLeftMate_eq_beta_qc`: **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`), for
  invertible `θ_□` the two descriptions of the `^*`-`^×` base change morphism
  `β_□ : L(q')^* p^× ⟶ (p')^× Lq^*` agree.
* `theta_vert_comp_qc`, `xiQc_vert_comp`: **Lemma 7.17** (`lem:base_change_mates_pasting`),
  items (1) (`lem:upper_star_lower_star_pastes_horizontally`) and (2)
  (`lem:lower_star_upper_cross_pastes_horizontally`): `θ` and `ξ` are compatible with horizontal
  pasting.
* `theta_horiz_comp_qc`: **Remark 7.18 (2)** (`rem:hor_pasting_bc2`), `θ` is compatible with
  vertical pasting (Lipman (3.7.2) (ii), Stacks 0E46).

## Implementation notes

The square, the functors and the adjunctions are those of `Mates.dqcPullPushData`: the category `Sp`
of quasi-compact quasi-separated algebraic spaces, `X ↦ D_qc(X)`, `Lf^* ⊣ Rf_*`, with the
isomorphisms `L(f ≫ g)^* ≅ Lf^* Lg^*` and `R(f ≫ g)_* ≅ Rg_* Rf_*` (GL26 Lemma 2.13,
`lem:spacey_Lipman_Hashimoto`).  The right adjoint `p^×` of `Rp_*` is `Mates.upperTimes` ([Stacks,
Tag 0E55]).  Each result is the instance
at `Mates.dqcPullPushData` of the corresponding result of
`library/TriangulatedCategories/Mates/BaseChange.lean`, which is proved there for any adjoint
pair of pseudofunctors (the abstract setting of §7.2); the proofs are recorded in the docstrings of
those results.  Mathlib's `CommSq.vert_comp` is GL26's horizontal pasting (Mathlib's `CommSq` being
drawn transposed).

## References

* GL26 §7.2; Lipman, *Notes on derived functors and Grothendieck duality*, (3.6.2), (3.7.2).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0E46 and 0E55.

## Tags

base change morphism, mates, conjugate natural transformations, algebraic spaces
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry

namespace DCAG.Mates

open DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Square

variable {X' X Z' Z : Sp B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-! ### The morphisms on `D_qc` and those of the abstract setting -/

/-- `λ` on `D_qc` is that of the adjoint pair of pseudofunctors `dqcPullPushData`. -/
theorem lamQc_eq (sq : CommSq p' q' q p) : lamQc sq = dqcPullPushData.lam sq := rfl

/-- `ρ` on `D_qc` is that of the adjoint pair of pseudofunctors `dqcPullPushData`. -/
theorem rhoQc_eq (sq : CommSq p' q' q p) : rhoQc sq = dqcPullPushData.rho sq := rfl

/-- `ϑ` on `D_qc` is that of the adjoint pair of pseudofunctors `dqcPullPushData`. -/
theorem thetaQc_eq (sq : CommSq p' q' q p) : thetaQc sq = dqcPullPushData.theta sq := rfl

/-- `ξ` on `D_qc` is that of the adjoint pair of pseudofunctors `dqcPullPushData`. -/
theorem xiQc_eq (sq : CommSq p' q' q p) :
    xiQc sq = dqcPullPushData.xi sq (upperTimesAdj p) (upperTimesAdj p') := rfl

/-- `β` on `D_qc` is that of the adjoint pair of pseudofunctors `dqcPullPushData`. -/
theorem betaQc_eq (sq : CommSq p' q' q p) [h : IsIso (thetaQc sq)] :
    betaQc sq = letI : IsIso (dqcPullPushData.theta sq) := h
      dqcPullPushData.beta sq (upperTimesAdj p) (upperTimesAdj p') := rfl

/-- **Lemma 7.12** (`lem:pseudofunctoriality_isos_are_conjugate`).  For a commutative square of
quasi-compact quasi-separated algebraic spaces, the pseudofunctoriality isomorphisms
`λ_□ : L(p')^* Lq^* ≅ L(q')^* Lp^*` and `ρ_□ : Rp_* Rq'_* ≅ Rq_* Rp'_*` on `D_qc` are conjugate
with respect to the composite adjunctions `L(q')^* Lp^* ⊣ Rp_* Rq'_*` and
`L(p')^* Lq^* ⊣ Rq_* Rp'_*`.

Source statement: The pseudofunctoriality isomorphisms \begin{displaymath} \begin{gathered}
\lambda_\square\colon \mathbf{L}(p^\prime)^\ast\mathbf{L}q^\ast
\xrightarrow{\cong}\mathbf{L}(q^\prime)^\ast\mathbf{L}p^\ast,\\ \rho_\square\colon
\mathbf{R}p_\ast\mathbf{R}q^\prime_\ast \xrightarrow{\cong}\mathbf{R}q_\ast\mathbf{R}p^\prime_\ast,
\end{gathered} \end{displaymath} are conjugate to each other (see \cite[Proposition
4.3.3]{Riehl:26}). -/
@[paper GL26 "lem:pseudofunctoriality_isos_are_conjugate"]
theorem conjugateEquiv_lam_qc (sq : CommSq p' q' q p) :
    conjugateEquiv ((adjQc p).comp (adjQc q')) ((adjQc q).comp (adjQc p')) (lamQc sq).hom =
      (rhoQc sq).hom := by
  rw [rhoQc_eq, lamQc_eq]
  exact dqcPullPushData.conjugateEquiv_lam sq

/-- **Lemma-Definition 7.13** (`def:upper_star_lower_star_bc`).  For a commutative square of
quasi-compact quasi-separated algebraic spaces, the `^*`-`_*` base change morphism
`θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` on `D_qc` is given by either description, with the same result:
(1) the left mate of `ρ_□` with respect to `L(q')^* ⊣ Rq'_*` and `Lq^* ⊣ Rq_*`; (2) the right mate
of `λ_□` with respect to `L(p')^* ⊣ Rp'_*` and `Lp^* ⊣ Rp_*` (`thetaQc`).

Source statement: The \textbf{$^\ast$-$_\ast$ base change morphism} \begin{equation}
\vartheta_\square\colon \mathbf{L}q^\ast\mathbf{R}p_\ast \to \mathbf{R}p^\prime_\ast
\mathbf{L}(q^\prime)^\ast \end{equation} is defined by any of the following descriptions, giving
rise to the same morphism: (1) The left mate of the pseudofunctoriality isomorphism
\begin{displaymath} \rho_\square\colon \mathbf{R}p_\ast\mathbf{R}q^\prime_\ast
\xrightarrow{\cong}\mathbf{R}q_\ast\mathbf{R}p^\prime_\ast \end{displaymath} with respect to the
adjunctions $\mathbf{L}(q^\prime)^\ast\dashv\mathbf{R}q^\prime_\ast$ and
$\mathbf{L}q^\ast\dashv\mathbf{R}q_\ast$. (2) The right mate of the pseudofunctoriality isomorphism
\begin{displaymath} \lambda_\square\colon \mathbf{L}(p^\prime)^\ast\mathbf{L}q^\ast
\xrightarrow{\cong}\mathbf{L}(q^\prime)^\ast\mathbf{L}p^\ast \end{displaymath} with respect to the
adjunctions $\mathbf{L}(p^\prime)^\ast\dashv\mathbf{R}p^\prime_\ast$ and
$\mathbf{L}p^\ast\dashv\mathbf{R}p_\ast$. -/
@[paper GL26 "def:upper_star_lower_star_bc"]
theorem thetaLeftMate_eq_theta_qc (sq : CommSq p' q' q p) :
    (mateEquiv (adjQc q') (adjQc q)).symm (rhoQc sq).hom =
      mateEquiv (adjQc p) (adjQc p') (lamQc sq).hom := by
  rw [rhoQc_eq, lamQc_eq]
  exact (dqcPullPushData.thetaLeftMate_eq_theta sq).trans (dqcPullPushData.theta_eq_mateEquiv sq)

/-- **Lemma-Definition 7.15** (`def:upper_star_upper_cross_bc`).  For a commutative square of
quasi-compact quasi-separated algebraic spaces with invertible `θ_□`, the `^*`-`^×` base change
morphism `β_□ : L(q')^* p^× ⟶ (p')^× Lq^*` on `D_qc` is given by either description, with the
same result: (1) the right mate of `θ_□⁻¹` with respect to `Rp_* ⊣ p^×` and `Rp'_* ⊣ (p')^×`
(`betaQc`); (2) the left mate of `ξ_□⁻¹` with respect to `Lq^* ⊣ Rq_*` and
`L(q')^* ⊣ Rq'_*`.

Source statement: Assume $\vartheta_\square$ is an isomorphism (equivalently, $\xi_\square$ is an
isomorphism). The \textbf{$^\ast$-$^\times$ base change morphism} \begin{equation}
\beta_\square\colon \mathbf{L}(q^\prime)^\ast p^\times \to (p^\prime)^\times\mathbf{L}q^\ast
\end{equation} is defined by any of the following equivalent descriptions, giving rise to the same
morphism: (1) The right mate of \begin{displaymath} \vartheta_\square^{-1}\colon
\mathbf{R}p^\prime_\ast \mathbf{L}(q^\prime)^\ast \to \mathbf{L}q^\ast\mathbf{R}p_\ast
\end{displaymath} with respect to the adjunctions $\mathbf{R}p_\ast\dashv p^\times$ and
$\mathbf{R}p_\ast^\prime\dashv(p^\prime)^\times$. (2) The left mate of \begin{displaymath}
\xi_\square^{-1}\colon p^\times\mathbf{R}q_\ast \to \mathbf{R}q^\prime_\ast(p^\prime)^\times
\end{displaymath} with respect to the adjunctions $\mathbf{L}q^\ast\dashv\mathbf{R}q_\ast$ and
$\mathbf{L}(q^\prime)^\ast \dashv \mathbf{R}q^\prime_\ast$. -/
@[paper GL26 "def:upper_star_upper_cross_bc"]
theorem betaLeftMate_eq_beta_qc (sq : CommSq p' q' q p) [IsIso (thetaQc sq)] :
    ∃ _ : IsIso (xiQc sq), (mateEquiv (adjQc q) (adjQc q')).symm (inv (xiQc sq)) = betaQc sq := by
  have h : IsIso (dqcPullPushData.theta sq) := by
    rw [← thetaQc_eq]
    infer_instance
  simp only [xiQc_eq, betaQc_eq]
  exact ⟨dqcPullPushData.instIsIsoXi sq _ _, dqcPullPushData.betaLeftMate_eq_beta sq _ _⟩

end Square

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.17 (1)** (`lem:upper_star_lower_star_pastes_horizontally`).  For a horizontal pasting
of two commutative squares of quasi-compact quasi-separated algebraic spaces (top row
`g' : X'' ⟶ X'`, `g : X' ⟶ X`, bottom row `h' : Y'' ⟶ Y'`, `h : Y' ⟶ Y`, vertical maps `f''`, `f'`,
`f`), the `^*`-`_*` base change morphism of the outer rectangle is, under the pseudofunctoriality
isomorphisms `L(h' ≫ h)^* ≅ L(h')^* Lh^*` and `L(g' ≫ g)^* ≅ L(g')^* Lg^*`, the composite
`(θ_l Lg^*) ∘ (L(h')^* θ_r)`.  This is also **Remark 7.18 (1)** (`rem:hor_pasting_bc1`), first
claim: Lipman's (3.7.2)(iii) and Stacks 0E47.

Source statement (Remark 7.18 (1)): \ref{lem:upper_star_lower_star_pastes_horizontally} is
\cite[(3.7.2) (iii)]{Lipman:2009} and
\cite[\href{https://stacks.math.columbia.edu/tag/0E47}{Tag 0E47}]{StacksProject}, whereas
\ref{lem:lower_star_upper_cross_pastes_horizontally} is claimed without proof at the end of the
proof of \cite[\href{https://stacks.math.columbia.edu/tag/0E5F}{Tag 0E5F}]{StacksProject}. Our
proofs for each claim make an explicit use of theory of mates, materialized in the form of
\Cref{lem:mates_double_cat_iso}. -/
@[paper GL26 "lem:upper_star_lower_star_pastes_horizontally",
  paper GL26 "rem:hor_pasting_bc1" "(Lemma 7.17 (1): Lipman (3.7.2)(iii), Stacks 0E47)"]
theorem theta_vert_comp_qc (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) :
    thetaQc (sl.vert_comp sr) =
      whiskerLeft (pushSp f) (pullCompQc h' h).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (thetaQc sr) (pullQc h'.hom) ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (pullQc g.hom) (thetaQc sl) ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (pullCompQc g' g).inv (pushSp f'') := by
  simp only [thetaQc_eq]
  exact dqcPullPushData.theta_vert_comp sl sr

/-- **Lemma 7.17 (2)** (`lem:lower_star_upper_cross_pastes_horizontally`).  For a horizontal pasting
of two commutative squares of quasi-compact quasi-separated algebraic spaces, the `_*`-`^×` base
change morphism of the outer rectangle is, under the pseudofunctoriality isomorphisms
`R(g' ≫ g)_* ≅ Rg_* Rg'_*` and `R(h' ≫ h)_* ≅ Rh_* Rh'_*`, the composite
`(ξ_r Rh'_*) ∘ (Rg_* ξ_l) : Rg_* Rg'_* (f'')^× ⟶ f^× Rh_* Rh'_*`.  This is also **Remark 7.18 (1)**
(`rem:hor_pasting_bc1`), second claim: the compatibility stated at the end of the proof of Stacks
0E5F; the source statement is quoted at `theta_vert_comp_qc`. -/
@[paper GL26 "lem:lower_star_upper_cross_pastes_horizontally",
  paper GL26 "rem:hor_pasting_bc1" "(Lemma 7.17 (2): claimed in Stacks 0E5F)"]
theorem xiQc_vert_comp (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) :
    xiQc (sl.vert_comp sr) =
      whiskerLeft (upperTimes f'') (pushCompQc g' g).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (xiQc sl) (pushSp g) ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (pushSp h') (xiQc sr) ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (pushCompQc h' h).inv (upperTimes f) := by
  simp only [xiQc_eq]
  exact dqcPullPushData.xi_vert_comp sl sr _ _ _

end Pasting

/-! ### Pasting in the `p`-direction (GL26's vertical pasting) -/

section PushPasting

variable {X₁' X₁ Z₁' Z₁ Z₂' Z₂ : Sp B S hS} {p'₁ : X₁' ⟶ Z₁'} {q'₁ : X₁' ⟶ X₁}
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
    thetaQc (s.horiz_comp t) =
      whiskerRight (pushCompQc p₁ p₂).hom (pullQc q₂.hom) ≫
        TwoSquare.hComp (thetaQc s) (thetaQc t) ≫
          whiskerLeft (pullQc q'₁.hom) (pushCompQc p'₁ p'₂).inv := by
  simp only [thetaQc_eq]
  exact dqcPullPushData.theta_horiz_comp s t

end PushPasting

end DCAG.Mates
