/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationCancellation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityRightAdjointBoundedBelow
public import TopicsForDerivedCategoriesInGeometry.Duality.Characterizations
public import TopicsForDerivedCategoriesInGeometry.Duality.Domination
public import TopicsForDerivedCategoriesInGeometry.Duality.ProperRestriction

/-!
# The map `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!` for algebraic spaces

[GL26, Lemma 2.21] (`lem:neeman186`; [Nee23, Theorem 1.8.6]): for
composable `f : Z ⟶ Y`, `g : Y ⟶ X` there is a natural `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!`, an
isomorphism (1) if `f` has finite tor-dimension, (2) if `g` is proper, (3) if `g ∘ f` is proper, (4)
on `D^+_qc(X)`.

## Main results

* `rho`: the map, for every such datum;
* `isIso_rho_app_of_dplusQc`: **case (4)**: `ρ` is invertible on `D^+_qc(X)` (`p₂^×` preserves
  `D^+_qc`, Stacks 0E56, and the base change map is invertible on `D^+_qc` for the open immersion
  `j₂`, `isIso_upperTimesBaseChange_app_of_isOpenImmersion`).

Case (2) (`g` proper) is `isIso_rho_app_of_isProper` (`RhoProper.lean`), case (3) (`g ∘ f` proper)
`isIso_rho_app_of_isProper_comp` (`RhoComposite.lean`).  The datum exists for composable separated
morphisms of finite type (`nonempty_rhoData`, `Nagata.lean`, Stacks 0F4D).  Case (1) (`f` of
finite tor-dimension) is `isIso_rho_app_of_hasFiniteTorDimension`
(`library/TopicsForDerivedCategoriesInGeometry/Duality/TorLocus/RhoFiniteTorDimension.lean`).

## Implementation notes

### The construction

It is that of [Nee23, Construction 9.8] and of Lipman's Notes, §4.8.  For compactifications
`f = p₁ ∘ j₁` (`j₁ : Z ⟶ Z'`), `g = p₂ ∘ j₂` (`j₂ : Y ⟶ Y'`) and a compactification
`p₁ ≫ j₂ = p₃ ∘ j₃` (`j₃ : Z' ⟶ W`, `p₃ : W ⟶ Y'`) of the intermediate morphism (`RhoData`),
`g ∘ f = (p₂ ∘ p₃) ∘ (j₃ ∘ j₁)` is a compactification (`RhoData.comp`), and `ρ` (`rho`) is the
composite

`(j₃j₁)^*(p₂p₃)^× ≅ j₁^*j₃^*p₃^×p₂^× ≅ j₁^*i^*u'^*p₃^×p₂^× ⟶ j₁^*i^*p'^×j₂^*p₂^×`
`  ≅ j₁^*i^×p'^×j₂^*p₂^× ≅ j₁^*p₁^×j₂^*p₂^×`

where `U' = W ×_{Y'} Y` with projections `u' : U' ⟶ W`, `p' : U' ⟶ Y`, and `i : Z' ⟶ U'` the open
and closed immersion induced by `j₃` and `p₁`: `δ` (`upperTimesCompIso`), Stacks 0D6D, the base
change map of the cartesian square `(u', p', p₃, j₂)` (Stacks 0E5D), `i^× ≅ Li^*`
(`upperTimesIsoPullQc`, GL26 Lemma 2.22's step) and `δ(i, p')` with `i ≫ p' = p₁`.  By the
independence of the compactification (`Domination.lean`), `f^!`, `g^!`, `(g ∘ f)^!` may be
computed with these compactifications.

## References

* [GL26] Lemmas 2.21 and 2.22.
* [Nee23] Theorem 1.8.6, Construction 9.8.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0D6D, 0E55, 0E56, 0E5D, 0F4D.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The trivial compactification `f = f ∘ 𝟙` of a proper morphism. -/
def Compactification.ofProper {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProper B S hS f.hom) : Compactification f where
  space := Y
  j := 𝟙 Y
  p := f
  isOpenImmersion_j := isOpenImmersion_of_isIso B S hS (𝟙 Y.1)
  isProper_p := hf
  fac := Category.id_comp f

/-- The space of the trivial compactification of `f : Y ⟶ X` is `Y`. -/
@[simp] theorem Compactification.ofProper_space {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProper B S hS f.hom) : (Compactification.ofProper f hf).space = Y :=
  rfl

/-- The open immersion of the trivial compactification is the identity. -/
@[simp] theorem Compactification.ofProper_j {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProper B S hS f.hom) : (Compactification.ofProper f hf).j = 𝟙 Y :=
  rfl

/-- The proper morphism of the trivial compactification of `f` is `f`. -/
@[simp] theorem Compactification.ofProper_p {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProper B S hS f.hom) : (Compactification.ofProper f hf).p = f :=
  rfl

section Rho

variable {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y} {g : Y ⟶ X} (D : RhoData f g)
  (hXN : IsNoetherian B S hS X.1) (hYN :
    IsNoetherian B S hS Y.1)

include hXN hYN in
/-- The finiteness facts used to define `ρ`: the spaces of the datum are Noetherian, so every
morphism in it satisfies the hypotheses of Stacks 0E55; `i` is an open immersion with closed
image; `u' : U' ⟶ W` is an open immersion and `p' : U' ⟶ Y` is proper. -/
theorem RhoData.facts :
    IsNoetherian B S hS D.c₁.space.1 ∧ IsNoetherian B S hS
      D.c₂.space.1 ∧
      IsNoetherian B S hS D.c₃.space.1 ∧ IsNoetherian B S hS
        D.U'.1 ∧
      IsOpenImmersion B S hS (pullback.fst D.c₃.p D.c₂.j).hom ∧
      IsProper B S hS (pullback.snd D.c₃.p D.c₂.j).hom ∧
      IsOpenImmersion B S hS D.i.hom ∧
      IsClosed (Set.range (pointsMap B S hS D.c₁.space.1 D.i.hom)) := by
  have hN₁ := BaseChange.isNoetherianSpace_of_isProperHom D.c₁.p hYN D.c₁.isProper_p
  have hN₂ := BaseChange.isNoetherianSpace_of_isProperHom D.c₂.p hXN D.c₂.isProper_p
  have hN₃ := BaseChange.isNoetherianSpace_of_isProperHom D.c₃.p hN₂ D.c₃.isProper_p
  have hsq := IsPullback.of_hasPullback D.c₃.p D.c₂.j
  have hp' : IsProper B S hS (pullback.snd D.c₃.p D.c₂.j).hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback hsq D.c₃.isProper_p
  have hNU := BaseChange.isNoetherianSpace_of_isProperHom (pullback.snd D.c₃.p D.c₂.j) hYN hp'
  have hu' : IsOpenImmersion B S hS (pullback.fst D.c₃.p D.c₂.j).hom :=
    isOpenImmersion_of_isPullback _ _ _ hsq.flip D.c₂.isOpenImmersion_j
  have : Mono (pullback.fst D.c₃.p D.c₂.j).hom := mono_of_isOpenImmersion B S hS _ hu'
  have hi : IsOpenImmersion B S hS D.i.hom :=
    isOpenImmersion_of_comp_mono B S hS D.i.hom (pullback.fst D.c₃.p D.c₂.j).hom (by
      rw [← ObjectProperty.FullSubcategory.comp_hom, pullback.lift_fst]
      exact D.c₃.isOpenImmersion_j)
  have hip : IsProper B S hS D.i.hom :=
    AlgebraicGeometry.Space.isProper_of_comp_of_isSeparated B S hS D.c₁.space.2 D.U'.2 Y.2 D.i.hom
      (pullback.snd D.c₃.p D.c₂.j).hom
      (by rw [← ObjectProperty.FullSubcategory.comp_hom, pullback.lift_snd]; exact D.c₁.isProper_p)
      hp'.1
  exact ⟨hN₁, hN₂, hN₃, hNU, hu', hp', hi,
    (isClosedMap_pointsMap_of_pullback_fst_id B S hS D.i.hom
      (hip.2.2 _ D.U'.2 (𝟙 _))).isClosed_range⟩

/-- **The map `ρ(f,g) : (g ∘ f)^! ⟶ f^! ∘ g^!`** (GL26 `lem:neeman186`; [Nee23, Theorem 1.8.6])
for the datum `D`, `X` and `Y` Noetherian: `rhoOfIso` for the isomorphism `i^× ≅ Li^*` of the open
and closed immersion `i` (`upperTimesIsoPullQc`). -/
def rho : upperShriek D.comp hXN.1 hXN.2.1 ⟶
    upperShriek D.c₂ hXN.1 hXN.2.1 ⋙ upperShriek D.c₁ hYN.1 hYN.2.1 :=
  have hF := D.facts hXN hYN
  rhoOfIso D hXN hYN (isQcqsHom_of_qcqs _ hF.1.1 hF.1.2.1 hF.2.2.2.1.2.1)
    (DCAG.Duality.upperTimesIsoPullQc D.i _ hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2)

/-- `ρ(f,g)_E` is an isomorphism once `Lj₁^* Li^*` of the base change map of `(u', p', p₃, j₂)` at
`p₂^× E` is one. -/
theorem isIso_rho_app (hp₂ : IsQcqsHom D.c₂.p) (hp₃ : IsQcqsHom D.c₃.p)
    (hj₂ : IsFlat B S hS D.c₂.j.hom) (E : (AlgebraicSpace.Dqc X).FullSubcategory)
    (h : IsIso ((pullQc D.c₁.j).map ((pullQc D.i).map
      ((upperTimesBaseChange (IsPullback.of_hasPullback D.c₃.p D.c₂.j) hp₃ hYN.1 hYN.2.1 hj₂).app
        ((upperTimes D.c₂.p hp₂).obj E))))) :
    IsIso ((rho D hXN hYN).app E) :=
  isIso_rhoOfIso_app D hXN hYN _ _ hp₂ hp₃ hj₂ E h

include hXN hYN in
/-- **Lemma 2.21, case (4)** (`lem:neeman186`; [Nee23, Theorem 1.8.6]): `ρ(f,g)` is an
isomorphism on `D^+_qc(X)`.  The only non-invertible constituent of `ρ` is `Lj₁^*Li^*` of the base
change map of `(u', p', p₃, j₂)` at `p₂^×E`; `p₂^×E ∈ D^+_qc(Y')` (Stacks 0E56), and that base
change map is invertible on `D^+_qc` (`isIso_upperTimesBaseChange_app_of_isOpenImmersion`).

Source statement: Let $f\colon Z \to Y$ and $g\colon Y \to X$ be a pair of composable $1$-morphisms
in $(\operatorname{Sp}/S)_{Noeth,sep,fp}$. Then the morphism $\rho(f,g)\colon (g \circ f)^! \to f^!
\circ g^!$ is an isomorphism if one of the following holds: […] (4) We restrict to the subcategory
$D^+_{\operatorname{qc}}(X)$. -/
@[paper GL26 "lem:neeman186" "(4)"]
theorem isIso_rho_app_of_dplusQc (E : (AlgebraicSpace.Dqc X).FullSubcategory)
    (hE : DplusQc X E.obj) :
    IsIso ((rho D hXN hYN).app E) := by
  have hF := D.facts hXN hYN
  have hp₂ := D.c₂.isQcqsHom_p hXN.1 hXN.2.1
  have hp₃ : IsQcqsHom D.c₃.p := isQcqsHom_of_qcqs _ hF.2.2.1.1 hF.2.2.1.2.1 hF.2.1.2.1
  have hj₂f : IsFlat B S hS D.c₂.j.hom :=
    isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS D.c₂.isOpenImmersion_j)
  have hj₂qc : IsQuasiCompact B S hS D.c₂.j.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS D.c₂.space.2 hF.2.1.2.1 hYN.1
      D.c₂.j.hom
  have hE' : DplusQc D.c₂.space ((upperTimes D.c₂.p hp₂).obj E).obj :=
    ⟨(quasicoherentDerivedRightAdjoint_boundedBelow D.c₂.p hF.2.1.1 hF.2.1.2.1
      hXN.2.1
      hXN.1).1 E hE.1, ((upperTimes D.c₂.p hp₂).obj E).property⟩
  have hγ : IsIso ((upperTimesBaseChange (IsPullback.of_hasPullback D.c₃.p D.c₂.j) hp₃ hYN.1
      hYN.2.1 hj₂f).app ((upperTimes D.c₂.p hp₂).obj E)) :=
    isIso_upperTimesBaseChange_app_of_isOpenImmersion (IsPullback.of_hasPullback _ _) hp₃
      D.c₃.isProper_p hF.2.2.1 hF.2.1 D.c₂.isOpenImmersion_j hj₂qc hYN.1 hYN.2.1 hj₂f _ hE'
  exact isIso_rho_app D hXN hYN hp₂ hp₃ hj₂f E inferInstance

end Rho

end DCAG.Duality
