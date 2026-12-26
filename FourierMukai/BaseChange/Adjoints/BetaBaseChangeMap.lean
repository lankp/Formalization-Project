/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.BaseChange.Adjoints.RelativeDual
public import FourierMukai.BaseChange.Adjoints.UpperShriekBaseChange
public import FourierMukai.Mates.BaseChangeMorphisms
public import FourierMukai.Mates.ThetaBaseChange

/-!
# The `^*`-`^×` base change map is the base change map of Stacks 0E5D

Guisado Villalgordo–Lank (GL26), §7.2, **Lemma-Definition 7.15**
(`def:upper_star_upper_cross_bc`) and §9, **Lemma 9.1** (`lem:base_change_relative_formula`),
**Lemma 9.2** (`lem:base_change_relative_dualizing_complex`).

GL26 defines the base change morphism `β_{f,g} : L(g')^* f^× ⟶ (f')^× Lg^*` of a fibered square as
that of Stacks 0E5D.  Here it is defined as the mate of `θ⁻¹` for the adjunctions `Rf_* ⊣ f^×`
(`BaseChange.upperTimesBeta`, Lemma-Definition 7.15 (1)), with `θ` the `^*`-`_*` base
change map of `Mates.dqcPullPushData`; AxiomMath defines the map of 0E5D as
`quasicoherentDerivedRightAdjointBaseChangeMap`.  This file proves that they are equal and draws the
consequences.

## Main results

* `theta_eq_squareBaseChange`: `θ` of `dqcPullPushData` is AxiomMath's base change map on `D_qc`
  (Stacks 07A7);
* `dqcPullPushData_adj_eq_quasicoherentDerivedModuleAdjunction`: the adjunction `Lf^* ⊣ Rf_*` of
  `dqcPullPushData` is AxiomMath's;
* `betaLeftMate_eq_rightAdjointBaseChange_map`: the left mate of `ξ⁻¹` is the composite of Stacks
  0E5D;
* **`upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`**: for a fibered square of
  quasi-compact quasi-separated algebraic spaces that is Tor independent, `β_{f,g}` is the base
  change map of Stacks 0E5D, as natural transformations; `isIso_upperTimesBeta_app_iff` is the
  componentwise consequence for invertibility;
* **`isIso_upperTimesBeta_app_of_isProper`**: GL26 Lemma 9.1 for `upperTimesBeta`;
* `betaStructure_eq_quasicoherentDerivedRightAdjointBaseChangeMap`: the morphism
  `β_{f,g}(𝒪_S)` inside `relativeDualBaseChange` (the map `θ_E` of Lemma 9.2) is the base change
  map of Stacks 0E5D at `𝒪_S`, followed by `(f')^×(Lg^*𝒪_S ≅ 𝒪_{S'})`.

## Implementation notes

`theta_eq_squareBaseChange` (`θ` is AxiomMath's `squareBaseChange`) is proved from
`Mates.dqcPullPushData_theta_eq_dqcBaseChange_of_isPullback`.

### Proof

By Lemma-Definition 7.15 (`PullPushData.betaLeftMate_eq_beta`), `β` is also the left mate of `ξ⁻¹`.
Written out, this is the composite of the unit of `Lq^* ⊣ Rq_*`, `ξ⁻¹` and the counit of
`L(q')^* ⊣ Rq'_*`, which is AxiomMath's `RightAdjointBaseChange.map`
(`betaLeftMate_eq_rightAdjointBaseChange_map`).  The adjunctions `Rf_* ⊣ f^×` of this library and of
AxiomMath are both `Adjunction.ofIsLeftAdjoint` of the same functor (equal by definition), and the
two `θ` agree by `theta_eq_squareBaseChange`.  The statements are equalities of natural
transformations whose two sides are compared by the kernel through their definitions, and components
are taken by `congrArg` (see `FourierMukai/BaseChange/ThetaSquare.lean`, "Why the statements are
spelled this way").

### Non-vacuity

`FourierMukai.Examples.isIso_upperTimesBeta_app_of_isProper_nonVacuity`: over an affine, locally
Noetherian base, the identity
square of the base space satisfies every hypothesis of
`isIso_upperTimesBeta_app_of_isProper` and of
`upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`.

## References

* GL26, §7.2, Lemma-Definition 7.15 (`def:upper_star_upper_cross_bc`); §9, Lemma 9.1
  (`lem:base_change_relative_formula`), Lemma 9.2 (`lem:base_change_relative_dualizing_complex`).
* Stacks Project, tags 07A7, 0E5D.

## Tags

base change, mate, right adjoint, upper cross functor, Tor independence, algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.Mates

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X' X Z' Z : Sp B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **`θ_□` of Lemma 2.13 is AxiomMath's base change map on `D_qc`** (GL26 Lemma-Definition 7.13,
`def:upper_star_lower_star_bc`; Stacks 07A7): for a fibered square of quasi-compact quasi-separated
algebraic spaces, the `^*`-`_*` base change map of `dqcPullPushData` is AxiomMath's
`squareBaseChange` (`quasicoherentDerivedBaseChange`). -/
theorem theta_eq_squareBaseChange (sq : IsPullback q'.hom p'.hom p.hom q.hom) :
    dqcPullPushData.theta (commSq_of_isPullback sq) =
      squareBaseChange B.contains_terminal sq X.property.1 X.property.2 Z.property.2 Z'.property.1
        Z'.property.2 :=
  (dqcPullPushData_theta_eq_dqcBaseChange_of_isPullback
    sq).trans rfl

/-- The adjunction `Lf^* ⊣ Rf_*` of `dqcPullPushData` is AxiomMath's adjunction on `D_qc`. -/
theorem dqcPullPushData_adj_eq_quasicoherentDerivedModuleAdjunction {X Y : Sp B S hS}
    (f : X ⟶ Y) :
    dqcPullPushData.adj f =
      quasicoherentDerivedModuleAdjunction B S hS f.hom (isQcqsHom f).qc (isQcqsHom f).qs := by
  ext E
  exact ((dqcPullPushData_adj_unit_app_hom f E).trans
    (ι_map_quasicoherentDerivedModuleAdjunction_unit_app B S hS f.hom _ _ E).symm)

section Mate

universe v₁ v₂ u₁ u₂

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮]
  (P : CategoricalPreliminaries.PullPushData.{v₁, u₁, v₂, u₂} 𝒮)
  {X' X Z' Z : 𝒮} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}
  {Cp : P.obj Z ⥤ P.obj X} {Cp' : P.obj Z' ⥤ P.obj X'}

/-- **The description 7.15 (2) of `β`, written out** (`eq:base_change_mate_formula`): the left mate
of `ξ⁻¹` with respect to `Lq^* ⊣ Rq_*` and `L(q')^* ⊣ Rq'_*` is the composite of the unit of
`Lq^* ⊣ Rq_*`, `ξ⁻¹` and the counit of `L(q')^* ⊣ Rq'_*`, which is AxiomMath's
`RightAdjointBaseChange.map` (Stacks 0E5D).  Here `a`, `a'` are these two adjunctions and `t` is
the base change map `θ`. -/
theorem betaLeftMate_eq_rightAdjointBaseChange_map (sq : CommSq p' q' q p)
    (cp : P.push p ⊣ Cp) (cp' : P.push p' ⊣ Cp') [IsIso (P.theta sq)]
    {a : P.pull q ⊣ P.push q} (ha : P.adj q = a) {a' : P.pull q' ⊣ P.push q'} (ha' : P.adj q' = a')
    {t : P.push p ⋙ P.pull q ⟶ P.pull q' ⋙ P.push p'} (ht : P.theta sq = t) :
    haveI : IsIso t := ht ▸ inferInstance
    P.betaLeftMate sq cp cp' = RightAdjointBaseChange.map cp cp' a a' t := by
  subst ha ha' ht
  ext K
  rw [RightAdjointBaseChange.map_app, CategoricalPreliminaries.PullPushData.betaLeftMate,
    mateEquiv_symm_apply]
  simp [CategoricalPreliminaries.PullPushData.xi, RightAdjointBaseChange.rightAdjointMate]

end Mate

/-- **The `^*`-`^×` base change map is the base change map of Stacks 0E5D** (GL26
Lemma-Definition 7.15, `def:upper_star_upper_cross_bc`): for a fibered square
`q' ≫ p = p' ≫ q` of quasi-compact quasi-separated algebraic spaces with `X` and `Z'` Tor
independent over `Z`, `upperTimesBeta` (the mate of `θ⁻¹` for `Rp_* ⊣ p^×`, `Rp'_* ⊣ (p')^×`) is
AxiomMath's `quasicoherentDerivedRightAdjointBaseChangeMap`, as natural transformations
`p^× ⋙ L(q')^* ⟶ Lq^* ⋙ (p')^×` of functors `D_qc(Z) ⥤ D_qc(X')`.

This is **Remark 7.16**: the description 7.15 (1) of `β` (Bergh–Schnürer's definition, the mate of
`θ⁻¹`) agrees with the description 7.15 (2), the left mate of `ξ⁻¹`, and the latter written out is
the map of Stacks 0E5D, which AxiomMath defines as the composite (`eq:base_change_mate_formula`) of
the unit of `Lq^* ⊣ Rq_*`, `ξ⁻¹` and the counit of `L(q')^* ⊣ Rq'_*`
(`RightAdjointBaseChange.map`).

Source statement (Remark 7.16): In \cite[Example 4.4]{Bergh/Schnurer:2020} and
\cite[\href{https://stacks.math.columbia.edu/tag/0E5D}{Tag 0E5D}]{StacksProject} we find two
different definitions for \eqref{eq:upper_star_upper_cross}. \Cref{def:upper_star_upper_cross_bc}
shows these two are the same. Indeed, \ref{def:upper_star_upper_cross_bc1} is exactly the
definition of the $^\ast$-$^\times$ base change morphism given in
\cite[Example 4.4]{Bergh/Schnurer:2020}. On the other hand, \ref{def:upper_star_upper_cross_bc2}
made out explicit is the composite $\mathbf{L}(q^\prime)^\ast p^\times
\xrightarrow{\mathbf{L}(q^\prime)^\ast p^\times(\eta_q)}
\mathbf{L}(q^\prime)^\ast p^\times\mathbf{R}q_\ast\mathbf{L}q^\ast
\xrightarrow{\mathbf{L}(q^\prime)^\ast(\xi_\square^{-1})\mathbf{L}q^\ast}
\mathbf{L}(q^\prime)^\ast \mathbf{R}q^\prime_\ast (p^\prime)^\times \mathbf{L}q^\ast
\xrightarrow{\epsilon_{q^\prime} (p^\prime)^\times\mathbf{L}q^\ast}
(p^\prime)^\times\mathbf{L}q^\ast$, where $\eta_q\colon 1\to\mathbf{R}q_\ast\mathbf{L}q^\ast$ is
the unit of $\mathbf{L}q^\ast\dashv\mathbf{R}q_\ast$, and
$\epsilon_{q^\prime}\colon \mathbf{L}(q^\prime)^\ast \mathbf{R}q^\prime_\ast \to 1$ is the counit of
$\mathbf{L}(q^\prime)^\ast \dashv\mathbf{R}q^\prime_\ast$. The composite
\eqref{eq:base_change_mate_formula} is exactly
\cite[\href{https://stacks.math.columbia.edu/tag/0E5D}{Tag 0E5D}]{StacksProject}; this coincides
with the description given in \cite[Exercise (3.10.4) (b)$^\prime$]{Lipman:2009}. -/
@[paper GL26 "7.16"]
theorem upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap
    (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hθ : IsIso (dqcPullPushData.theta
      (commSq_of_isPullback sq)))
    (hTor : TorIndependent X.obj.2 Z'.obj.2 Z.obj.2 p.hom.hom q.hom.hom) :
    upperTimesBeta sq hθ =
      quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq X.property.1 X.property.2
        Z.property.2 Z'.property.1 Z'.property.2 hTor :=
  (dqcPullPushData.betaLeftMate_eq_beta (commSq_of_isPullback sq) (upperTimesAdj p)
      (upperTimesAdj p')).symm.trans
    (betaLeftMate_eq_rightAdjointBaseChange_map dqcPullPushData (commSq_of_isPullback sq)
      (upperTimesAdj p) (upperTimesAdj p')
      (dqcPullPushData_adj_eq_quasicoherentDerivedModuleAdjunction q)
      (dqcPullPushData_adj_eq_quasicoherentDerivedModuleAdjunction q')
      (theta_eq_squareBaseChange sq))

/-- Componentwise form of `upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`:
`β_□(E)` is invertible if and only if the base change map of Stacks 0E5D is invertible at `E`. -/
theorem isIso_upperTimesBeta_app_iff (sq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hθ : IsIso (dqcPullPushData.theta
      (commSq_of_isPullback sq)))
    (hTor : TorIndependent X.obj.2 Z'.obj.2 Z.obj.2 p.hom.hom q.hom.hom)
    (E : (AlgebraicSpace.Dqc Z.obj).FullSubcategory) :
    IsIso ((upperTimesBeta sq hθ).app E) ↔
      IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq X.property.1
        X.property.2
        Z.property.2 Z'.property.1 Z'.property.2 hTor).app E) :=
  iff_of_eq (congrArg
    (fun t : upperTimes p ⋙
        dqcPullPushData.pull q' ⟶
      dqcPullPushData.pull q ⋙
        upperTimes p' ↦ IsIso (NatTrans.app t E))
    (upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap sq hθ hTor))

/-- **Lemma 9.1** (`lem:base_change_relative_formula`), for `upperTimesBeta`: in a fibered square of
quasi-compact quasi-separated algebraic spaces `g' : Y' ⟶ Y`, `f' : Y' ⟶ X'`, `f : Y ⟶ X`,
`g : X' ⟶ X` with `X`, `X'` Noetherian and `f` proper, flat and of finite presentation, the base
change morphism `β_{f,g}(E) : L(g')^* f^× E ⟶ (f')^× Lg^* E` is an isomorphism for every
`E ∈ D_qc(X)`.  It is `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper` for the
description of the base change map in Lemma-Definition 7.15 (Remark 7.16).  The hypothesis `hθ`
holds for every such square (Stacks 08IR, `isIso_theta_of_torIndep`); it is the
instance under which `upperTimesBeta` is defined. -/
@[paper GL26 "lem:base_change_relative_formula" "for β of Lemma-Definition 7.15"]
theorem isIso_upperTimesBeta_app_of_isProper {Y X X' Y' : Sp B S hS} {f : Y ⟶ X} {g
    : X' ⟶ X}
    {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (sq : IsPullback g'.hom f'.hom f.hom g.hom)
    (hXN : IsNoetherian B S hS B.contains_terminal X.obj.1)
    (hX'N : IsNoetherian B S hS B.contains_terminal X'.obj.1)
    (hf : IsProper B S hS f.hom.hom) (hfl : IsFlat B S hS f.hom.hom)
    (hfp : IsFinitePresentation B S hS f.hom.hom)
    (hθ : IsIso (dqcPullPushData.theta
      (commSq_of_isPullback sq)))
    (E : (AlgebraicSpace.Dqc X.obj).FullSubcategory) :
    IsIso ((upperTimesBeta sq hθ).app E) :=
  (isIso_upperTimesBeta_app_iff sq hθ (torIndependent_of_isFlat_left f.hom g.hom hfl) E).mpr
    (isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper sq hXN hX'N hf hfl hfp
      E)

/-- **The base change morphism inside Lemma 9.2 is that of Stacks 0E5D** (GL26 Lemma 9.2,
`lem:base_change_relative_dualizing_complex`, `eq:base_change_relative_dual`): `betaStructure`,
the morphism `L(g')^* f^×𝒪_S ⟶ (f')^×𝒪_{S'}` from which `relativeDualBaseChange` (the morphism
`θ_E` of Lemma 9.2) is built, is the base change map of Stacks 0E5D at `𝒪_S` followed by
`(f')^×(Lg^*𝒪_S ≅ 𝒪_{S'})`, for every Tor independent fibered square of quasi-compact
quasi-separated algebraic spaces. -/
theorem betaStructure_eq_quasicoherentDerivedRightAdjointBaseChangeMap
    {Y X X' Y' : Sp B S hS} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
    (sq : IsPullback g'.hom f'.hom f.hom g.hom)
    (hθ : IsIso (dqcPullPushData.theta
      (commSq_of_isPullback sq)))
    (hTor : TorIndependent Y.obj.2 X'.obj.2 X.obj.2 f.hom.hom g.hom.hom) :
    betaStructure sq hθ =
      (quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq Y.property.1
        Y.property.2
        X.property.2 X'.property.1 X'.property.2 hTor).app (structureQcObj X.obj) ≫
      (upperTimes f').map
        (pullStructureQcIso g.hom).hom :=
  congrArg
    (fun t : upperTimes f ⋙
        dqcPullPushData.pull g' ⟶
      dqcPullPushData.pull g ⋙
        upperTimes f' ↦
      NatTrans.app t (structureQcObj X.obj) ≫
        (upperTimes f').map
          (pullStructureQcIso g.hom).hom)
    (upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap sq hθ hTor)

end FourierMukai.BaseChange

#print axioms FourierMukai.BaseChange.theta_eq_squareBaseChange
open FourierMukai.BaseChange in
#print axioms dqcPullPushData_adj_eq_quasicoherentDerivedModuleAdjunction
open FourierMukai.BaseChange in
#print axioms betaLeftMate_eq_rightAdjointBaseChange_map
open FourierMukai.BaseChange in
#print axioms upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap
#print axioms FourierMukai.BaseChange.isIso_upperTimesBeta_app_iff
open FourierMukai.BaseChange in
#print axioms isIso_upperTimesBeta_app_of_isProper
open FourierMukai.BaseChange in
#print axioms betaStructure_eq_quasicoherentDerivedRightAdjointBaseChangeMap
