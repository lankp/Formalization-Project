/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Duality.FlatPerfectBaseChange
public import FourierMukai.Duality.ShriekCoherent
public import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjointBaseChangeAffineIso
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationBaseChange

/-!
# GL26 Lemma 9.1: upper shriek base change, for the base change map of Stacks 0E5D

Guisado Villalgordo–Lank (GL26), §9, **Lemma 9.1** (`lem:base_change_relative_formula`): for a
fibered square of Noetherian algebraic spaces

```
Y' --g'--> Y
|f'        |f
v          v
X' --g---> X
```

with `f` proper, flat and of finite presentation, the base change morphism of Stacks 0E5D,
`L(g')^* f^× E ⟶ (f')^× Lg^* E`, is an isomorphism for every `E ∈ D_qc(X)`
(`isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper`).
(GL26 writes `S` for `X`; for `f` proper, `f^! ≅ f^×`, GL26 Lemma 2.22.)

## Main results

* `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper`: **Lemma 9.1**, for the
  base change map of Stacks 0E5D.
* `rightAdjointBaseChange_map_eq_mateEquiv_inv`: the base change map of Stacks 0E5D is the mate
  of the inverse of `θ` (the description of GL26 Lemma-Definition 7.15).

## Implementation notes

The map is AxiomMath's `quasicoherentDerivedRightAdjointBaseChangeMap` (Stacks 0E5D), for the Tor
independence of `X'` and `Y` over `X` given by the flatness of `f`; `g` is arbitrary.  For proper
`f` one has `f^! ≅ f^×` (GL26 Lemma 2.22), and GL26 defines the base change morphisms of upper
shriek functors as those of Stacks 0E5D through this isomorphism.  The map is the mate of `θ⁻¹`
(GL26 Lemma-Definition 7.15), by `rightAdjointBaseChange_map_eq_mateEquiv_inv`; the lemma for
that description is `isIso_upperTimesBeta_app_of_isProper`, in
`FourierMukai/BaseChange/Adjoints/BetaBaseChangeMap.lean`.

The proof is GL26's.  For an étale presentation `s : U ⟶ X` by an affine scheme, the cube over
`(f, g)` with `V = X' ×_X U` decomposes the outer rectangle in two ways, and

* `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_paste_horiz` and
  `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_paste_horiz` are the two uses of
  the pasting of base change maps (GL26 Lemma 7.21 (2), which is Stacks 0E5F, AxiomMath's
  `quasicoherentDerivedRightAdjointBaseChangeMap_horizontal`), the second with the descent along
  a flat surjective morphism (GL26 Lemma 2.15);
* `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_of_isFlat` is GL26 Lemma
  2.23, for the squares over `s` and `V ⟶ X'`;
* `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_of_isAffineSpace` is the
  square over `V ⟶ U`, by an étale presentation of `V` and Stacks 0E5I (AxiomMath's
  `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isFlat`);
* `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_comp_of_isEtale` is the outer rectangle,
  decomposed through `U`.

## References

* GL26, §9, Lemma 9.1 (`lem:base_change_relative_formula`); Lemma-Definition 7.15
  (`def:upper_star_upper_cross_bc`); Lemmas 2.15, 2.22, 2.23, 7.21.
* Stacks Project, tags 0E5D, 0E5F, 0E5I.

## Tags

base change, upper shriek, right adjoint, Tor independence, proper flat morphism, algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.BaseChange

open FourierMukai.AlgebraicSpace FourierMukai.Duality FourierMukai.IntegralTransform

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

section Mate

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {DX : Type u₁} {DY : Type u₂} {DX' : Type u₃} {DY' : Type u₄}
  [Category.{v₁} DX] [Category.{v₂} DY] [Category.{v₃} DX'] [Category.{v₄} DY']
  {Rf : DX ⥤ DY} {a : DY ⥤ DX} {Rf' : DX' ⥤ DY'} {a' : DY' ⥤ DX'}
  {Lg : DY ⥤ DY'} {Rg : DY' ⥤ DY} {Lg' : DX ⥤ DX'} {Rg' : DX' ⥤ DX}

/-- **The base change map of Stacks 0E5D is the mate of the inverse of `θ`**: AxiomMath's
`RightAdjointBaseChange.map` (the unit of `Lg ⊣ Rg`, the inverse of the mate of `θ` under the
composite adjunctions, the counit of `Lg' ⊣ Rg'`) is the mate of `θ⁻¹` for `Rf ⊣ a` and
`Rf' ⊣ a'`, the description of GL26 Lemma-Definition 7.15 (`def:upper_star_upper_cross_bc`).  Both
transpose to `θ⁻¹` followed by `Lg` of the counit (`map_app_eq_homEquiv`, `mateEquiv_apply`). -/
theorem rightAdjointBaseChange_map_eq_mateEquiv_inv (adjF : Rf ⊣ a) (adjF' : Rf' ⊣ a')
    (adjG : Lg ⊣ Rg) (adjG' : Lg' ⊣ Rg') (θ : Rf ⋙ Lg ⟶ Lg' ⋙ Rf') [IsIso θ] :
    RightAdjointBaseChange.map adjF adjF' adjG adjG' θ = mateEquiv adjF adjF' (inv θ) := by
  ext K
  rw [RightAdjointBaseChange.map_app_eq_homEquiv, mateEquiv_apply, Adjunction.homEquiv_unit]
  simp [NatIso.isIso_inv_app]

end Mate

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The base change map of Stacks 0E5D depends on the square only through its arrows. -/
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_congr
    {X Y X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {g₁ g₂ : X' ⟶ X} {f' : Y' ⟶ X'}
    {u₁ u₂ : Y' ⟶ Y} (hu : u₁ = u₂) (hg : g₁ = g₂) (sq₁ : IsPullback u₁ f' f g₁)
    (sq₂ : IsPullback u₂ f' f g₂) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y)
    (hXqs : IsQuasiSeparatedSpace X) (hX'qc : IsQuasiCompactSpace B S hS X'.1)
    (hX'qs : IsQuasiSeparatedSpace X')
    (hT₁ : TorIndependent Y.2 X'.2 X.2 f.hom g₁.hom)
    (hT₂ : TorIndependent Y.2 X'.2 X.2 f.hom g₂.hom)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (h₁ : IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq₁ hYqc hYqs
      hXqs hX'qc hX'qs
      hT₁).app E)) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq₂ hYqc hYqs hXqs
      hX'qc hX'qs
      hT₂).app E) := by
  subst hu hg
  exact h₁

/-- **Pasting of invertible base change maps** (GL26 Lemma 7.21 (2),
`lem:upper_star_upper_cross_pastes_horizontally`; Stacks 0E5F): for two horizontally composed
fibered squares, if the base change maps `β_{f,g}(E)` and `β_{f',t}(Lg^* E)` of Stacks 0E5D are
invertible, so is that of the outer rectangle, `β_{f,t ≫ g}(E)`. -/
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_paste_horiz
    {X Y X' Y' X'' Y'' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'}
    {g' : Y' ⟶ Y} {t : X'' ⟶ X'} {f'' : Y'' ⟶ X''} {t' : Y'' ⟶ Y'}
    (sq : IsPullback g' f' f g) (sq' : IsPullback t' f'' f' t)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqs : IsQuasiSeparatedSpace X) (hY'qc : IsQuasiCompactSpace B S hS Y'.1)
    (hY'qs : IsQuasiSeparatedSpace Y') (hX'qc : IsQuasiCompactSpace B S hS X'.1)
    (hX'qs : IsQuasiSeparatedSpace X')
    (hX''qc : IsQuasiCompactSpace B S hS X''.1)
    (hX''qs : IsQuasiSeparatedSpace X'')
    (hT : TorIndependent Y.2 X'.2 X.2 f.hom g.hom)
    (hT' : TorIndependent Y'.2 X''.2 X'.2 f'.hom t.hom)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (h : IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hYqc hYqs hXqs
      hX'qc hX'qs
      hT).app E))
    (h' : IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq' hY'qc hY'qs
      hX'qs hX''qc
      hX''qs hT').app ((quasicoherentDerivedModulePullback g).obj E))) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal (sq'.paste_horiz sq)
      hYqc hYqs hXqs
      hX''qc hX''qs (torIndependent_rectangle_horizontal sq hT hT')).app E) := by
  rw [quasicoherentDerivedRightAdjointBaseChangeMap_horizontal B.contains_terminal sq sq' hYqc hYqs
    hXqs hY'qc
    hY'qs hX'qc hX'qs hX''qc hX''qs hT hT' E]
  exact IsIso.comp_isIso'
    (inferInstanceAs (IsIso ((quasicoherentDerivedModulePullbackCompIso t' g').app _).inv))
    (IsIso.comp_isIso' (Functor.map_isIso _ _) (IsIso.comp_isIso' h'
      (Functor.map_isIso _ ((quasicoherentDerivedModulePullbackCompIso t g).app E).hom)))

/-- **Descent of invertibility of the base change map**: for two horizontally composed fibered
squares with `t' : Y'' ⟶ Y'` flat and surjective, if the base change maps of Stacks 0E5D of the
outer rectangle, `β_{f,t ≫ g}(E)`, and of the left square, `β_{f',t}(Lg^* E)`, are invertible, so
is `β_{f,g}(E)`.  By GL26 Lemma 7.21 (2) (`lem:upper_star_upper_cross_pastes_horizontally`;
Stacks 0E5F) `L(t')^* β_{f,g}(E)` is invertible, and `L(t')^*` detects the vanishing of the cone
(GL26 Lemma 2.15, `lem:zero_object_via_covers`, (4) ⇒ (1), in the form
`AlgebraicSpace.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective`). -/
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_paste_horiz
    {X Y X' Y' X'' Y'' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'}
    {g' : Y' ⟶ Y} {t : X'' ⟶ X'} {f'' : Y'' ⟶ X''} {t' : Y'' ⟶ Y'}
    (sq : IsPullback g' f' f g) (sq' : IsPullback t' f'' f' t)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqs : IsQuasiSeparatedSpace X) (hY'qc : IsQuasiCompactSpace B S hS Y'.1)
    (hY'qs : IsQuasiSeparatedSpace Y') (hX'qc : IsQuasiCompactSpace B S hS X'.1)
    (hX'qs : IsQuasiSeparatedSpace X')
    (hX''qc : IsQuasiCompactSpace B S hS X''.1)
    (hX''qs : IsQuasiSeparatedSpace X'')
    (hT : TorIndependent Y.2 X'.2 X.2 f.hom g.hom)
    (hT' : TorIndependent Y'.2 X''.2 X'.2 f'.hom t.hom)
    (ht'f : IsFlat B S hS t'.hom) (ht's : IsSurjective B S hS t'.hom)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (h : IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal
      (sq'.paste_horiz sq) hYqc hYqs
      hXqs hX''qc hX''qs (torIndependent_rectangle_horizontal sq hT hT')).app E))
    (h' : IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq' hY'qc hY'qs
      hX'qs hX''qc
      hX''qs hT').app ((quasicoherentDerivedModulePullback g).obj E))) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hYqc hYqs hXqs
      hX'qc hX'qs
      hT).app E) := by
  rw [quasicoherentDerivedRightAdjointBaseChangeMap_horizontal B.contains_terminal sq sq' hYqc hYqs
    hXqs hY'qc
    hY'qs hX'qc hX'qs hX''qc hX''qs hT hT' E] at h
  have h1 := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
    (inferInstanceAs (IsIso ((quasicoherentDerivedModulePullbackCompIso t' g').app _).inv)) h
  have h2 := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (IsIso.comp_isIso' h'
    (Functor.map_isIso _ ((quasicoherentDerivedModulePullbackCompIso t g).app E).hom)) h1
  let φ := (quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hYqc hYqs hXqs
    hX'qc hX'qs
    hT).app E
  have hφ : IsIso ((pull t').map φ.hom) :=
    Iso.isIso_hom ((ObjectProperty.ι _).mapIso (@asIso _ _ _ _ _ h2))
  have : IsIso ((ObjectProperty.ι _).map φ) :=
    FourierMukai.AlgebraicSpace.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective t' ht'f ht's
      φ.hom
      (by exact ((quasicoherentDerivedRightAdjoint B.contains_terminal f hYqc hYqs hXqs ⋙
        quasicoherentDerivedModulePullback g').obj E).property)
      (by exact ((quasicoherentDerivedModulePullback g ⋙ quasicoherentDerivedRightAdjoint
        B.contains_terminal f'
        hY'qc hY'qs hX'qs).obj E).property) hφ
  exact isIso_of_reflects_iso φ (ObjectProperty.ι _)

/-- **Upper shriek base change along a flat morphism** (GL26 Lemma 2.23, `lem:neeman188`, for `f`
proper, flat and of finite presentation): in a fibered square of Noetherian algebraic spaces with
`g` flat, `β_{f,g}(E)` is invertible for every `E ∈ D_qc(X)`. -/
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_of_isFlat
    {X Y X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'}
    {g' : Y' ⟶ Y} (sq : IsPullback g' f' f g) (hXN : IsNoetherian B S hS B.contains_terminal X.1)
    (hX'N : IsNoetherian B S hS B.contains_terminal X'.1) (hf : IsProper B S hS f.hom)
    (hfl : IsFlat B S hS f.hom)
    (hfp : IsFinitePresentation B S hS f.hom) (hg : IsFlat B S hS g.hom)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq
      (isNoetherianSpace_of_isProperHom f hXN hf).1
      (isNoetherianSpace_of_isProperHom f hXN hf).2.1
      hXN.2.1 hX'N.1 hX'N.2.1 (torIndependent_of_isFlat_left f g hfl)).app E) :=
  have hYN := isNoetherianSpace_of_isProperHom f hXN hf
  isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect sq
    ⟨hYN.1, hYN.2.1, hXN.2.1, hfp.2.1, hfp.2.2⟩ hf hYN hXN hX'N hg
    (isPerfect_of_isFlat_of_isLocallyOfFinitePresentation f' (isFlatHom_of_isPullback sq hfl)
      ((isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sq hfp).1) E

/-- **Upper shriek base change over an affine base**: in a fibered square of Noetherian algebraic
spaces with `b : Y ⟶ X` proper, flat and of finite presentation and `X` an affine scheme,
`β_{b,a}(E)` is invertible for every `a : X' ⟶ X` and every `E ∈ D_qc(X)`.  For an étale
presentation `r : W ⟶ X'` by an affine scheme, `β_{b,r ≫ a}(E)` is invertible by Stacks 0E5I and
`β_{b',r}(La^* E)` by GL26 Lemma 2.23 (`lem:neeman188`), and invertibility descends along the base
change of `r`. -/
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_of_isAffineSpace
    {X Y X' Y' : AlgebraicSpaces B S hS} {b : Y ⟶ X} {a : X' ⟶ X} {b' : Y' ⟶ X'}
    {a' : Y' ⟶ Y} (sq : IsPullback a' b' b a) (hXN : IsNoetherian B S hS B.contains_terminal X.1)
    (hXaff : IsAffineSpace B S hS X.1) (hX'N : IsNoetherian B S hS B.contains_terminal X'.1)
    (hb : IsProper B S hS b.hom) (hbfl : IsFlat B S hS b.hom)
    (hbfp : IsFinitePresentation B S hS b.hom)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq
      (isNoetherianSpace_of_isProperHom b hXN hb).1
      (isNoetherianSpace_of_isProperHom b hXN hb).2.1
      hXN.2.1 hX'N.1 hX'N.2.1 (torIndependent_of_isFlat_left b a hbfl)).app E) := by
  have hYN := isNoetherianSpace_of_isProperHom b hXN hb
  have hb'p : IsProper B S hS b'.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hb
  have hb'fl : IsFlat B S hS b'.hom := isFlatHom_of_isPullback sq hbfl
  have hb'fp : IsFinitePresentation B S hS b'.hom :=
    (isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sq hbfp
  have hY'N := isNoetherianSpace_of_isProperHom b' hX'N hb'p
  obtain ⟨W, hrsurj, hWaff, -, hWN, -⟩ := exists_noetherian_chart X' hX'N
  let r := chartToSpace B S hS X' W
  have hrfl : IsFlat B S hS r.hom :=
    isFlat_of_isEtale B S hS (isEtale_chartToSpace B S hS X' W)
  have sqW := IsPullback.of_hasPullback b' r
  exact isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_paste_horiz sq sqW hYN.1
    hYN.2.1 hXN.2.1 hY'N.1 hY'N.2.1 hX'N.1 hX'N.2.1 hWN.1 hWN.2.1 _
    (torIndependent_of_isFlat_left b' r hb'fl) (isFlatHom_of_isPullback sqW.flip hrfl)
    (isSurjective_of_isPullback B S hS sqW.flip hrsurj) E
    (isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isFlat B.contains_terminal
      (sqW.paste_horiz sq) hb
      hbfl hbfp hXaff (isAffineSpace_yoneda B S hS _ hWaff) E)
    (isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_of_isFlat sqW hX'N hWN
      hb'p hb'fl hb'fp hrfl _)

/-- **Upper shriek base change through an étale chart**: for `f : Y ⟶ X` proper, flat and of finite
presentation between Noetherian algebraic spaces, `s : U ⟶ X` étale from an affine scheme and
`a : V ⟶ U`, `β_{f,a ≫ s}(E)` is invertible for every `E ∈ D_qc(X)`.  The square is the pasting of
the squares over `s` (GL26 Lemma 2.23, `lem:neeman188`) and over `a`
(`isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_of_isAffineSpace`). -/
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_comp_of_isEtale
    {X Y U V V' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {s : U ⟶ X} {a : V ⟶ U} {b' : V' ⟶ V}
    {w : V' ⟶ Y} (sq : IsPullback w b' f (a ≫ s)) (hXN :
      IsNoetherian B S hS B.contains_terminal X.1)
    (hUN : IsNoetherian B S hS B.contains_terminal U.1) (hVN :
      IsNoetherian B S hS B.contains_terminal V.1)
    (hUaff : IsAffineSpace B S hS U.1) (hs : IsEtale B S hS s.hom)
    (hf : IsProper B S hS f.hom) (hfl : IsFlat B S hS f.hom)
    (hfp : IsFinitePresentation B S hS f.hom)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq
      (isNoetherianSpace_of_isProperHom f hXN hf).1
      (isNoetherianSpace_of_isProperHom f hXN hf).2.1
      hXN.2.1 hVN.1 hVN.2.1 (torIndependent_of_isFlat_left f (a ≫ s) hfl)).app E) := by
  have hYN := isNoetherianSpace_of_isProperHom f hXN hf
  have sqU := IsPullback.of_hasPullback f s
  have sqA := IsPullback.of_right' sq sqU
  let b := pullback.snd f s
  have hb : IsProper B S hS b.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sqU hf
  have hbfl : IsFlat B S hS b.hom := isFlatHom_of_isPullback sqU hfl
  have hbfp : IsFinitePresentation B S hS b.hom :=
    (isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sqU hfp
  have hU'N := isNoetherianSpace_of_isProperHom b hUN hb
  exact isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_congr (sqU.lift_fst _ _ _) rfl
    (sqA.paste_horiz sqU) sq hYN.1 hYN.2.1 hXN.2.1 hVN.1 hVN.2.1 _ _ E
    (isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_paste_horiz sqU sqA
      hYN.1 hYN.2.1 hXN.2.1 hU'N.1 hU'N.2.1 hUN.1 hUN.2.1 hVN.1 hVN.2.1
      (torIndependent_of_isFlat_left f s hfl) (torIndependent_of_isFlat_left b a hbfl) E
      (isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_of_isFlat sqU hXN hUN
        hf hfl hfp (isFlat_of_isEtale B S hS hs) E)
      (isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_of_isAffineSpace sqA
        hUN hUaff hVN hb hbfl hbfp _))

/-- **Lemma 9.1** (`lem:base_change_relative_formula`, upper shriek base change), for the base
change map of Stacks 0E5D: in a fibered square of Noetherian algebraic spaces with `f : Y ⟶ X`
proper, flat and of finite presentation, `L(g')^* f^× E ⟶ (f')^× Lg^* E` is an isomorphism for
every `E ∈ D_qc(X)`.

Source statement: Consider a fibered square of Noetherian algebraic spaces where $f$ is proper,
finitely presented, and flat. Then the base change morphism
\cite[\href{https://stacks.math.columbia.edu/tag/0E5D}{Tag 0E5D}]{StacksProject}
$\beta_{f,g}(E)\colon \mathbf{L}(g^\prime)^\ast f^!E \to (f^\prime)^!\mathbf{L}g^\ast E$ is an
isomorphism for every $E\in D_{\operatorname{qc}}(S)$.

For proper `f` the functor `f^!` is `f^×` (Lemma 2.22, `lem:neeman187`), and the base change map
of upper shriek functors is that of Stacks 0E5D for `f^×`. -/
@[paper GL26 "lem:base_change_relative_formula"]
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper {X Y X' Y' :
    AlgebraicSpaces B S hS} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'}
    {g' : Y' ⟶ Y} (sq : IsPullback g' f' f g) (hXN : IsNoetherian B S hS B.contains_terminal X.1)
    (hX'N : IsNoetherian B S hS B.contains_terminal X'.1) (hf : IsProper B S hS f.hom)
    (hfl : IsFlat B S hS f.hom)
    (hfp : IsFinitePresentation B S hS f.hom)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq
      (isNoetherianSpace_of_isProperHom f hXN hf).1
      (isNoetherianSpace_of_isProperHom f hXN hf).2.1
      hXN.2.1 hX'N.1 hX'N.2.1 (torIndependent_of_isFlat_left f g hfl)).app E) := by
  have hYN := isNoetherianSpace_of_isProperHom f hXN hf
  have hf'p : IsProper B S hS f'.hom :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback sq hf
  have hf'fl : IsFlat B S hS f'.hom := isFlatHom_of_isPullback sq hfl
  have hf'fp : IsFinitePresentation B S hS f'.hom :=
    (isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sq hfp
  have hY'N := isNoetherianSpace_of_isProperHom f' hX'N hf'p
  -- an affine étale presentation `s : U ⟶ X`, and `V = X' ×_X U` with `s₂ : V ⟶ X'`, `a : V ⟶ U`
  obtain ⟨U, hssurj, hsaff, -, hUN, -⟩ := exists_noetherian_chart X hXN
  let s := chartToSpace B S hS X U
  have hsét : IsEtale B S hS s.hom := isEtale_chartToSpace B S hS X U
  have sqV := IsPullback.of_hasPullback g s
  let s₂ := pullback.fst g s
  let a := pullback.snd g s
  have hVN := isNoetherian_of_isPullback_of_isEtale sqV.flip hsét hUN hXN hX'N
  have hs₂f := isFlat_of_isEtale B S hS (isEtale_of_isPullback B S hS _ _ _ _ sqV.flip hsét)
  -- the rectangle over `s₂ ≫ g = a ≫ s`, for its decompositions through `X'` and through `U`
  have sqV' := IsPullback.of_hasPullback f' s₂
  have big : IsPullback (pullback.fst f' s₂ ≫ g') (pullback.snd f' s₂) f (a ≫ s) :=
    sqV.w ▸ sqV'.paste_horiz sq
  exact isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_paste_horiz sq sqV' hYN.1
    hYN.2.1 hXN.2.1 hY'N.1 hY'N.2.1 hX'N.1 hX'N.2.1 hVN.1 hVN.2.1 _
    (torIndependent_of_isFlat_left f' s₂ hf'fl) (isFlatHom_of_isPullback sqV'.flip hs₂f)
    (isSurjective_of_isPullback B S hS sqV'.flip
      (isSurjective_of_isPullback B S hS sqV.flip hssurj)) E
    (isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_congr rfl sqV.w.symm big
      (sqV'.paste_horiz sq) hYN.1 hYN.2.1 hXN.2.1 hVN.1 hVN.2.1 _ _ E
      (isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_comp_of_isEtale big hXN hUN hVN
        (isAffineSpace_yoneda B S hS _ hsaff) hsét hf hfl hfp E))
    (isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper_of_isFlat sqV' hX'N
      hVN hf'p hf'fl hf'fp hs₂f _)

end FourierMukai.BaseChange

open FourierMukai.BaseChange in
#print axioms isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_congr
open FourierMukai.BaseChange in
#print axioms isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper
open FourierMukai.BaseChange in
#print axioms rightAdjointBaseChange_map_eq_mateEquiv_inv
