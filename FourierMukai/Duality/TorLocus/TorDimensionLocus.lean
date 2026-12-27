/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Duality.TorLocus.Compactifications
public import FourierMukai.Duality.TorLocus.CompactifiedChart

/-!
# Base change of `(-)^×` where the proper morphism has finite Tor-dimension

Let `W = X ×_Z Y` be a cartesian square of Noetherian algebraic spaces with `g : X ⟶ Z` proper and
`v : Y ⟶ Z` flat.  Over an open subspace of `W` on which `f : W ⟶ Y` has finite Tor-dimension, the
base change map `Lu^*g^× ⟶ f^×Lv^*` is an isomorphism, and the two functors respect coproducts.
This is [Nee23, Theorem 6.10] for algebraic spaces.

## Main results

* `FourierMukai.Duality.IsEtaleLocallyProjective.of_isProjectiveOverAffine`: a morphism
  that is projective over affine schemes is projective over an étale cover.
* `FourierMukai.Duality.exists_compactifiedChart`: an étale chart of `X` with its two
  compactifications.
* `FourierMukai.Duality.baseChange_of_hasFiniteTorDimension`: the theorem.
* `FourierMukai.Duality.preservesCoproducts_upperTimes_comp_pullQc_of_isOpenImmersion`:
  the coproducts for the trivial square.

## References

* [Nee23, Theorem 6.10]

## Tags

Grothendieck duality, base change, coproducts, compactification, finite Tor-dimension
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A morphism to a Noetherian algebraic space that is projective over affine schemes is projective
over an étale cover by an affine scheme. -/
theorem IsEtaleLocallyProjective.of_isProjectiveOverAffine {X Z : AlgebraicSpaces B S hS}
    {f : X ⟶ Z} (hf : IsProjectiveOverAffine f.hom) (hZN :
      Space.IsNoetherian B S hS B.contains_terminal Z.1) :
    IsEtaleLocallyProjective f := by
  obtain ⟨U, hs, _, -, -, -⟩ := exists_noetherian_chart Z hZN
  obtain ⟨P, π, t, sq, n, i, hi, hiπ⟩ := isProjectiveOverAffine_iff.1 hf U.1.left U.1.hom
  let j : P ⟶ projectiveSpaceSite n U.1.left := Over.homMk (ObjectProperty.homMk i) (by
    refine ObjectProperty.hom_ext _ ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ U.1.left.hom.hom) hiπ).trans
      (congrArg InducedCategory.Hom.hom (Over.w π)))
  have hj : j ≫ projectiveSpaceSiteHom n U.1.left = π :=
    Over.OverMorphism.ext (ObjectProperty.hom_ext _ hiπ)
  refine isEtaleLocallyProjective_iff.2 ⟨n, U.1.left, inferInstance,
    ObjectProperty.homMk U.1.hom, representedSpace P, ObjectProperty.homMk t,
    representedSpaceMap B S hS j, isEtale_chartToSpace B S hS Z U, hs, ?_,
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (@AlgebraicGeometry.IsClosedImmersion.{u}) j).2 hi⟩
  refine IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) ?_
  rw [← hj, Functor.map_comp] at sq
  exact sq

/-- **An étale chart with its two compactifications** ([Nee23, proof of Theorem 6.10]): for
`g : X ⟶ Z` proper between Noetherian algebraic spaces there are an étale surjective morphism
`q' ∘ i₀ : V ⟶ X`, an open immersion `i₀` of `V` into a space `X₂` proper over `X`, and a proper
morphism `g' : X₂ ⟶ X₁` over `g` to a space `X₁` proper over `Z`, in which `V` is open with
`g'⁻¹(V) = V`.  Both `q : X₁ ⟶ Z` and `q' : X₂ ⟶ X` are projective over étale covers. -/
theorem exists_compactifiedChart {X Z : AlgebraicSpaces B S hS} (g : X ⟶ Z)
    (hgp : Space.IsProper B S hS g.hom) (hZN : Space.IsNoetherian B S hS B.contains_terminal Z.1) :
    ∃ (V X₂ X₁ : AlgebraicSpaces B S hS) (i₀ : V ⟶ X₂) (g' : X₂ ⟶ X₁) (q : X₁ ⟶ Z) (q' : X₂ ⟶ X),
      g' ≫ q = q' ≫ g ∧ IsPullback i₀ (𝟙 V) g' (i₀ ≫ g') ∧
      Space.IsOpenImmersion B S hS i₀.hom ∧ Space.IsOpenImmersion B S hS (i₀ ≫ g').hom ∧
      Space.IsEtale B S hS (i₀ ≫ q').hom ∧ IsSurjective B S hS (i₀ ≫ q').hom ∧
      Space.IsProper B S hS g'.hom ∧ Space.IsProper B S hS q.hom ∧
      Space.IsProper B S hS q'.hom ∧ IsEtaleLocallyProjective q ∧ IsEtaleLocallyProjective q' := by
  have hXN := BaseChange.isNoetherianSpace_of_isProperHom g hZN hgp
  obtain ⟨U, hs, _, -, hUN, -⟩ := exists_noetherian_chart X hXN
  let α : representedSpace U.1.left ⟶ X := ObjectProperty.homMk U.1.hom
  have hα : Space.IsEtale B S hS α.hom := isEtale_chartToSpace B S hS X U
  obtain ⟨X₂, X₁, q', g', q, i, hq', hg', hq, hc, hi, hiα, hig, sqV, hA', hA, -⟩ :=
    exists_compactifications hXN hZN g hgp U.1.left α
      ⟨isLocallyOfFiniteType_of_isEtale' B S hS _ hα,
        isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2 hXN.2.1 hUN.1 _⟩
  exact ⟨_, X₂, X₁, i, g', q, q', hc, sqV, hi, hig, by rwa [hiα], by rwa [hiα], hg', hq, hq',
    .of_isProjectiveOverAffine hA hZN, .of_isProjectiveOverAffine hA' hXN⟩

/-- **Theorem 6.10** for Noetherian algebraic spaces: let `W = X ×_Z Y` be a cartesian square with
`v : Y ⟶ Z` flat and `g : X ⟶ Z` proper, and let `ι : W₀ ⟶ W` be an open subspace on which
`f : W ⟶ Y` has finite Tor-dimension.  For every morphism `ρ : R ⟶ W₀` from a quasi-compact
quasi-separated algebraic space, the functor `L(ι ∘ ρ)^*` sends the base change map
`Φ : Lu^*g^× ⟶ f^×Lv^*` to an isomorphism, and `L(ι ∘ ρ)^*Lu^*g^×` respects coproducts.

Source statement: As in Notation 5.8 suppose we are given a 2-cartesian square of noetherian stacks
`W = X ×_Z Y`.  Assume that `g` is of finite type, separated, concentrated and universally
quasi-proper, and that `v` is flat. […] Let $\overline{U} \subset W$ be the open subset of all the
points at which `f` is of finite Tor-dimension.  Consider the base-change map `Φ : u^*g^× ⟶ f^×v^*`;
if `ρ : U ⟶ W` is a morphism whose image lies in the open subset $\overline{U} \subset W$, then
`ρ^*Φ : ρ^*u^*g^× ⟶ ρ^*f^×v^*` is an isomorphism, and the isomorphic functors
`ρ^*u^*g^× ≅ ρ^*f^×v^*` respect coproducts.

Here `g` is proper: separated, of finite type and universally closed, where the source has
separated, of finite type and universally quasi-proper.  The other omitted hypotheses concern
stacks: quasi-affine diagonals, étale covers with the resolution property, and compact generation,
which Noetherian algebraic spaces have.  The set $\overline{U}$ of the source is that of all points
at which `f` has finite Tor-dimension.  Here `W₀` is any open subspace on which `f` has finite
Tor-dimension; as `f` is pseudo-coherent, $\overline{U}$ is open by [Nee23, Corollary 5.15], and
`W₀` may be $\overline{U}$.  The space `R`, the `U` of the source, is quasi-compact and
quasi-separated. -/
@[paper Nee23 "6.10"]
theorem baseChange_of_hasFiniteTorDimension {W X Y Z W₀ R : AlgebraicSpaces B S hS} {u : W ⟶ X}
    {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z} (sq : IsPullback u f g v) (hg : IsQcqsHom g)
    (hgp : Space.IsProper B S hS g.hom) (hZN : Space.IsNoetherian B S hS B.contains_terminal Z.1)
    (hYN : Space.IsNoetherian B S hS B.contains_terminal Y.1) (hvf : Space.IsFlat B S hS v.hom)
    (ι : W₀ ⟶ W)
    (hι : Space.IsOpenImmersion B S hS ι.hom) (hιf : HasFiniteTorDimension (ι ≫ f)) (ρ : R ⟶ W₀)
    (hρ : IsQcqsHom ρ) :
    (∀ E, IsIso ((pullQc (ρ ≫ ι)).map ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E))) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
        ((upperTimes g hg ⋙ pullQc u) ⋙ pullQc (ρ ≫ ι)) := by
  obtain ⟨V, X₂, X₁, i₀, g', q, q', hc, sqV, hi₀, hi₁, hα, hαs, hg'p, hqp, hq'p, hq, hq'⟩ :=
    exists_compactifiedChart g hgp hZN
  exact baseChange_of_compactifiedChart sq hg hgp hZN hYN hvf ι hι hιf hc sqV hi₀ hi₁ hα hαs hg'p
    hqp hq'p hq hq' ρ hρ

/-- **[Nee23, Theorem 6.10] on an open subspace**: the base change map `Lu^*g^× ⟶ f^×Lv^*` restricts
to an isomorphism on every open subspace of `W` on which `f` has finite Tor-dimension, and
`Lu^*g^×` followed by the restriction respects coproducts. -/
theorem baseChange_of_isOpenImmersion {W X Y Z W₀ : AlgebraicSpaces B S hS} {u : W ⟶ X}
    {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z} (sq : IsPullback u f g v) (hg : IsQcqsHom g)
    (hgp : Space.IsProper B S hS g.hom) (hZN : Space.IsNoetherian B S hS B.contains_terminal Z.1)
    (hYN : Space.IsNoetherian B S hS B.contains_terminal Y.1) (hvf : Space.IsFlat B S hS v.hom)
    (ι : W₀ ⟶ W)
    (hι : Space.IsOpenImmersion B S hS ι.hom) (hιf : HasFiniteTorDimension (ι ≫ f)) :
    (∀ E, IsIso ((pullQc ι).map ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E))) ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
        ((upperTimes g hg ⋙ pullQc u) ⋙ pullQc ι) := by
  have hW₀N := isNoetherian_of_isOpenImmersion_of_isPullback sq hgp hYN hι
  have h := baseChange_of_hasFiniteTorDimension sq hg hgp hZN hYN hvf ι hι hιf (𝟙 W₀)
    (isQcqsHom_of_qcqs _ hW₀N.1 hW₀N.2.1 hW₀N.2.1)
  rwa [Category.id_comp] at h

/-- **[Nee23, Theorem 6.10] for the trivial square**: for `g : X ⟶ Z` proper, `Z` Noetherian, and an
open subspace `ι : W₀ ⟶ X` on which `g` has finite Tor-dimension, `Lι^*g^×` respects coproducts. -/
theorem preservesCoproducts_upperTimes_comp_pullQc_of_isOpenImmersion
    {X Z W₀ : AlgebraicSpaces B S hS} {g : X ⟶ Z} (hg : IsQcqsHom g)
    (hgp : Space.IsProper B S hS g.hom) (hZN : Space.IsNoetherian B S hS B.contains_terminal Z.1)
    (ι : W₀ ⟶ X)
    (hι : Space.IsOpenImmersion B S hS ι.hom) (hιg : HasFiniteTorDimension (ι ≫ g)) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (upperTimes g hg ⋙ pullQc ι) := by
  have sq : IsPullback (𝟙 X) g g (𝟙 Z) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have h := (baseChange_of_isOpenImmersion sq hg hgp hZN hZN
    (isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS _)) ι hι hιg).2 J
  exact preservesColimitsOfShape_of_natIso (Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft _ (pullQcIdIso X) ≪≫ Functor.rightUnitor _) _)

end FourierMukai.Duality
