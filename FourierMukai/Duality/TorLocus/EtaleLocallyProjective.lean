/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Duality.TorLocus.EtaleCoverBaseChange

/-!
# Morphisms projective over an étale cover

A morphism `g : X ⟶ Z` of algebraic spaces is projective over an étale cover of `Z` if, after base
change to an affine scheme `T` étale and surjective over `Z`, it factors through a closed immersion
into `ℙⁿ_T`.  This holds for the projection of the projective bundle of a coherent module on a
Noetherian `Z`, and for its restriction to a closed subspace.  For such `g` this file states the
three parts of [Nee23, Proposition 6.8].

## Main definitions

* `IsEtaleLocallyProjective`: morphisms projective over an étale cover.

## Main results

* `IsEtaleLocallyProjective.of_isPullback`: stability under base change;
* `isZero_pullQc_pullQc_upperTimes_iff_of_isEtale`: [Nee23, Proposition 6.8 (iii)];
* `IsEtaleLocallyProjective.baseChange`: the three parts of [Nee23, Proposition 6.8] together.

## References

* [Nee23, Notation 6.4, Proposition 6.8]

## Tags

Grothendieck duality, base change, projective morphism, étale cover, algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Morphisms projective over an étale cover**: there is an étale cover `θ : T ⟶ Z` by an affine
scheme such that the base change of `g : X ⟶ Z` to `T` is the composite of a closed immersion into
`ℙⁿ_T`, for some `n`, and the projection. -/
def IsEtaleLocallyProjective {X Z : AlgebraicSpaces B S hS} (g : X ⟶ Z) : Prop :=
  ∃ (n : ℕ) (T : BigFppfOver B S hS) (_ : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    (θ : representedSpace T ⟶ Z) (X₁ : AlgebraicSpaces B S hS) (θX : X₁ ⟶ X)
    (j : X₁ ⟶ representedSpace (projectiveSpaceSite n T)),
    Space.IsEtale B S hS θ.hom ∧ IsSurjective B S hS θ.hom ∧
      IsPullback θX (j ≫ representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) g θ ∧
        Space.IsClosedImmersion B S hS j.hom

/-- `g` is projective over an étale cover if and only if there are data as in the definition. -/
theorem isEtaleLocallyProjective_iff {X Z : AlgebraicSpaces B S hS} {g : X ⟶ Z} :
    IsEtaleLocallyProjective g ↔
      ∃ (n : ℕ) (T : BigFppfOver B S hS) (_ : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
        (θ : representedSpace T ⟶ Z) (X₁ : AlgebraicSpaces B S hS) (θX : X₁ ⟶ X)
        (j : X₁ ⟶ representedSpace (projectiveSpaceSite n T)),
        Space.IsEtale B S hS θ.hom ∧ IsSurjective B S hS θ.hom ∧
          IsPullback θX (j ≫ representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) g θ ∧
            Space.IsClosedImmersion B S hS j.hom :=
  .rfl

/-- The base change of a closed subspace of `ℙⁿ_T` along a morphism `T' ⟶ T` of quasi-compact
schemes of the site is a closed subspace of `ℙⁿ_{T'}`. -/
theorem exists_isPullback_projectiveSpace {n : ℕ} {T T' : BigFppfOver B S hS}
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj T)]
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj T')] {X₁ : AlgebraicSpaces B S hS}
    (j : X₁ ⟶ representedSpace (projectiveSpaceSite n T))
    (hj : Space.IsClosedImmersion B S hS j.hom) (t : T' ⟶ T) :
    ∃ (X₂ : AlgebraicSpaces B S hS) (k : X₂ ⟶ X₁)
      (j' : X₂ ⟶ representedSpace (projectiveSpaceSite n T')),
      Space.IsClosedImmersion B S hS j'.hom ∧
        IsPullback k (j' ≫ representedSpaceMap B S hS (projectiveSpaceSiteHom n T'))
          (j ≫ representedSpaceMap B S hS (projectiveSpaceSiteHom n T))
          (representedSpaceMap B S hS t) := by
  have h : IsPullback (representedSpaceMap B S hS (projectiveSpaceSiteMap n T t))
      (representedSpaceMap B S hS (projectiveSpaceSiteHom n T'))
      (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) (representedSpaceMap B S hS t) :=
    IsPullback.of_map_of_faithful (ObjectProperty.ι _)
      ((isPullback_projectiveSpaceSiteMap n T t).map yoneda)
  have hk := IsPullback.of_hasPullback j (representedSpaceMap B S hS (projectiveSpaceSiteMap n T t))
  exact ⟨_, _, _, (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
    (AlgebraicSpaces.isPullback_hom B S hS hk) hj, hk.paste_vert h⟩

/-- Being projective over an étale cover is stable under base change to a Noetherian algebraic
space. -/
theorem IsEtaleLocallyProjective.of_isPullback {X X' Z Z' : AlgebraicSpaces B S hS} {a : X' ⟶ X}
    {g' : X' ⟶ Z'} {g : X ⟶ Z} {b : Z' ⟶ Z} (h : IsEtaleLocallyProjective g)
    (sq : IsPullback a g' g b) (hZN : Space.IsNoetherian B S hS B.contains_terminal Z.1)
    (hZ'N : Space.IsNoetherian B S hS B.contains_terminal Z'.1) : IsEtaleLocallyProjective g' := by
  obtain ⟨n, T, _, θ, X₁, θX, j, hθ, hθs, sqθ, hj⟩ := h
  have hTN : Space.IsNoetherian B S hS B.contains_terminal (representedSpace T).1 :=
    isNoetherian_of_isEtale_of_isAffineSpace B S hS B.contains_terminal (representedSpace T).2 Z.2
      θ.hom hθ
      ⟨T, inferInstance, ⟨Iso.refl _⟩⟩ hZN.2.2
  have sqR := IsPullback.of_hasPullback θ b
  have hRN := isNoetherian_of_isPullback_of_isEtale sqR hθ hTN hZN hZ'N
  obtain ⟨W, hcs, _, -, -, -⟩ := exists_noetherian_chart _ hRN
  let c : representedSpace W.1.left ⟶ pullback θ b := ObjectProperty.homMk W.1.hom
  have hc : Space.IsEtale B S hS c.hom := isEtale_chartToSpace B S hS _ W
  let t : W.1.left ⟶ T := yoneda.preimage (c ≫ pullback.fst θ b).hom
  have ht : representedSpaceMap B S hS t = c ≫ pullback.fst θ b :=
    ObjectProperty.hom_ext _ (yoneda.map_preimage _)
  obtain ⟨X₂, k, j', hj', sqk⟩ := exists_isPullback_projectiveSpace j hj t
  have h₁ := sqk.paste_horiz sqθ
  rw [ht, Category.assoc, sqR.w, ← Category.assoc] at h₁
  have h₂ : sq.lift _ _ (h₁.w.trans (Category.assoc _ _ _).symm) ≫ a = _ := sq.lift_fst _ _ _
  rw [← h₂] at h₁
  refine ⟨n, W.1.left, inferInstance, c ≫ pullback.snd θ b, X₂, _, j',
    isEtale_comp B S hS hc (isEtale_of_isPullback_of_isAlgebraicSpace B S hS
      (AlgebraicSpaces.isPullback_hom B S hS sqR.flip) (pullback θ b).2 Z'.2 (representedSpace T).2
        Z.2 hθ), isSurjective_comp B S hS hcs (isSurjective_of_isPullback B S hS sqR hθs),
    h₁.of_right (sq.lift_snd _ _ _) sq, hj'⟩

/-! ### [Nee23, Proposition 6.8] -/

/-- **Proposition 6.8**, part (iii), for Noetherian algebraic spaces: let `W = X ×_Z Y` be a
cartesian square with `v : Y ⟶ Z` flat and `g : X ⟶ Z` proper, let `r : U ⟶ W` be an open subspace
on which `f : W ⟶ Y` has finite Tor-dimension, and let `θ : T ⟶ Z` be an étale cover by an affine
scheme such that the base change of `g` to `T` factors through a closed immersion into `ℙⁿ_T`.  Then
`Lr^*Lu^*g^×z = 0` if and only if `Lr^*Lu^*Lg^*z = 0`, for `z ∈ D_qc(Z)`.

Source statement: Let the conventions be as in Notation 6.4, but now assume that `θ_Z : \bar Z ⟶ Z`
is an étale cover with `\bar Z` satisfying the resolution property.  Then part (iii) of Notation 6.4
is true.

Part (iii) of Notation 6.4 is the equivalence of `u'^*u^*g^×z ≅ u'^*f^×v^*z = 0` and
`u'^*u^*g^*z ≅ u'^*f^*v^*z = 0`, for the open immersion `u' : U ⟶ W`.

The source asks that the base change of `g` to `\bar Z` factor through a closed immersion into a
projective bundle `𝐏(S')`.  This gives the hypothesis here: `\bar Z` has an étale cover by an affine
scheme `T`, over which `S'` is a quotient of a free module of finite rank, so that `𝐏(S')` is closed
in some `ℙⁿ_T`. -/
@[paper Nee23 "6.8" "(iii)"]
theorem isZero_pullQc_pullQc_upperTimes_iff_of_isEtale {U W X Y Z X₁ : AlgebraicSpaces B S hS}
    {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z} {r : U ⟶ W} (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hgp : Space.IsProper B S hS g.hom)
    (hZN : Space.IsNoetherian B S hS B.contains_terminal Z.1)
    (hYN : Space.IsNoetherian B S hS B.contains_terminal Y.1)
    (hvf : Space.IsFlat B S hS v.hom) (hr : Space.IsOpenImmersion B S hS r.hom)
    (hrf : HasFiniteTorDimension (r ≫ f)) {n : ℕ} {T : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] {θ : representedSpace T ⟶ Z}
    (hθ : Space.IsEtale B S hS θ.hom) (hθs : IsSurjective B S hS θ.hom) {θX : X₁ ⟶ X}
    {j : X₁ ⟶ representedSpace (projectiveSpaceSite n T)}
    (sqθ : IsPullback θX (j ≫ representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) g θ)
    (hj : Space.IsClosedImmersion B S hS j.hom)
    (z : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsZero ((pullQc r).obj ((pullQc u).obj ((upperTimes g hg).obj z))) ↔
      IsZero ((pullQc r).obj ((pullQc u).obj ((pullQc g).obj z))) := by
  have hTN : Space.IsNoetherian B S hS B.contains_terminal (representedSpace T).1 :=
    isNoetherian_of_isEtale_of_isAffineSpace B S hS B.contains_terminal (representedSpace T).2 Z.2
      θ.hom hθ
      ⟨T, inferInstance, ⟨Iso.refl _⟩⟩ hZN.2.2
  have hθq := isQcqsHom_of_qcqs θ hTN.1 hTN.2.1 hZN.2.1
  have hUN := isNoetherian_of_isOpenImmersion_of_isPullback sq hgp hYN hr
  have hk := isQcqsHom_of_qcqs (r ≫ u) hUN.1 hUN.2.1 hg.srcQs
  have hq := isSmooth_isProper_projectiveSpaceSiteHom n T
  let e := quasicoherentDerivedModulePullbackCompIso r u
  have hc' (J : Type u) :
      PreservesColimitsOfShape (Discrete J) (upperTimes g hg ⋙ pullQc (r ≫ u)) :=
    @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _
      (Functor.isoWhiskerLeft (upperTimes g hg) e)
      (preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isEtale_of_isSmooth sq hg hgp hZN
        hYN hvf hr hrf hTN hθ hθs sqθ hj hq.2 hq.1 J)
  have he (K) : IsZero ((pullQc r).obj ((pullQc u).obj K)) ↔ IsZero ((pullQc (r ≫ u)).obj K) :=
    (e.app K).isZero_iff
  exact (he _).trans ((isZero_pullQc_upperTimes_iff_of_isEtale g hg (r ≫ u) hk hZN.1 hc' hθq hθ hθs
    (fun M ↦ (he _).symm.trans ((isZero_pullQc_pullQc_upperTimes_pushQc_iff sq hg hgp hZN hYN hvf hr
      hrf hθ hθq sqθ hj M).trans (he _))) z).trans (he _).symm)

/-- [Nee23, Proposition 6.8] for a proper morphism `g : X ⟶ Z` of Noetherian algebraic spaces which
is projective over an étale cover of `Z`: let `W = X ×_Z Y` with `v : Y ⟶ Z` flat, and let
`r : U ⟶ W` be an open subspace on which `f : W ⟶ Y` has finite Tor-dimension.  Then `Lr^*` inverts
the base change map `Lu^*g^× ⟶ f^×Lv^*`, the functor `Lr^*Lu^*g^×` respects coproducts, and it kills
the same objects as `Lr^*Lu^*Lg^*`. -/
theorem IsEtaleLocallyProjective.baseChange {U W X Y Z : AlgebraicSpaces B S hS}
    {u : W ⟶ X} {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z} {r : U ⟶ W} (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hgp : Space.IsProper B S hS g.hom)
    (hZN : Space.IsNoetherian B S hS B.contains_terminal Z.1)
    (hYN : Space.IsNoetherian B S hS B.contains_terminal Y.1)
    (hvf : Space.IsFlat B S hS v.hom) (hr : Space.IsOpenImmersion B S hS r.hom)
    (hrf : HasFiniteTorDimension (r ≫ f)) (h : IsEtaleLocallyProjective g) :
    (∀ E, IsIso ((pullQc r).map ((upperTimesBaseChange sq hg hYN.1 hYN.2.1 hvf).app E))) ∧
      (∀ J : Type u, PreservesColimitsOfShape (Discrete J)
        ((upperTimes g hg ⋙ pullQc u) ⋙ pullQc r)) ∧
      ∀ z, IsZero ((pullQc r).obj ((pullQc u).obj ((upperTimes g hg).obj z))) ↔
        IsZero ((pullQc r).obj ((pullQc u).obj ((pullQc g).obj z))) := by
  obtain ⟨n, T, _, θ, X₁, θX, j, hθ, hθs, sqθ, hj⟩ := h
  have hTN : Space.IsNoetherian B S hS B.contains_terminal (representedSpace T).1 :=
    isNoetherian_of_isEtale_of_isAffineSpace B S hS B.contains_terminal (representedSpace T).2 Z.2
      θ.hom hθ
      ⟨T, inferInstance, ⟨Iso.refl _⟩⟩ hZN.2.2
  have hq := isSmooth_isProper_projectiveSpaceSiteHom n T
  exact ⟨isIso_pullQc_map_upperTimesBaseChange_app_of_isEtale_of_isSmooth sq hg hgp hZN hYN hvf hr
      hrf hTN hθ hθs sqθ hj hq.2 hq.1,
    preservesCoproducts_upperTimes_comp_pullQc_comp_pullQc_of_isEtale_of_isSmooth sq hg hgp hZN hYN
      hvf hr hrf hTN hθ hθs sqθ hj hq.2 hq.1,
    isZero_pullQc_pullQc_upperTimes_iff_of_isEtale sq hg hgp hZN hYN hvf hr hrf hθ hθs sqθ hj⟩

/-- [Nee23, Proposition 6.8 (iii)] for the trivial square: let `g : X ⟶ Z` be a proper morphism of
Noetherian algebraic spaces which is projective over an étale cover of `Z`, and let `r : U ⟶ X` be
an open subspace on which `g` has finite Tor-dimension.  Then `Lr^*g^×` and `Lr^*Lg^*` kill the same
objects of `D_qc(Z)`. -/
theorem IsEtaleLocallyProjective.isZero_pullQc_upperTimes_iff {U X Z : AlgebraicSpaces B S hS}
    {g : X ⟶ Z} {r : U ⟶ X} (hg : IsQcqsHom g) (hgp : Space.IsProper B S hS g.hom)
    (hZN : Space.IsNoetherian B S hS B.contains_terminal Z.1)
    (hr : Space.IsOpenImmersion B S hS r.hom)
    (hrf : HasFiniteTorDimension (r ≫ g)) (h : IsEtaleLocallyProjective g)
    (z : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsZero ((pullQc r).obj ((upperTimes g hg).obj z)) ↔
      IsZero ((pullQc r).obj ((pullQc g).obj z)) := by
  have sq : IsPullback (𝟙 X) g g (𝟙 Z) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have he (K : (AlgebraicSpace.Dqc X).FullSubcategory) :
      IsZero ((pullQc r).obj ((pullQc (𝟙 X)).obj K)) ↔ IsZero ((pullQc r).obj K) :=
    ((pullQc r).mapIso ((pullQcIdIso X).app K)).isZero_iff
  exact (he _).symm.trans (((h.baseChange sq hg hgp hZN hZN
    (isFlat_of_isEtale B S hS (isEtale_of_isIso B S hS _)) hr hrf).2.2 z).trans (he _))

end FourierMukai.Duality
