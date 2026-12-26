/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Duality.RhoComposite
public import FourierMukai.Statements.NonVacuity
public import StacksFrontier.AlgebraicGeometry.Spaces.NagataCompactification.Nagata
public import StacksFrontier.AlgebraicGeometry.Spaces.OpenSubspaceGeneralizations
public import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedTfae

/-!
# Compactifications exist (Nagata, Stacks 0F4D), and so do the data defining `ρ`

GL26 `sec:duality_functors` defines `f^! := Lj^* ∘ p^×` for a compactification `f = p ∘ j` of a
separated morphism of finite type ([Nee23, Construction 9.4]), which exists by Nagata's theorem for
algebraic spaces (Stacks 0F4D; Conrad–Lieblich–Olsson).  This file brings AxiomMath's theorem
(`AlgebraicGeometry.Space.hasCompactification_of_isSeparated_of_isFiniteType`) to the structure
`Duality.Compactification`:

* `nonempty_compactification`: a separated morphism of finite type `f : Y ⟶ X` with `X`
  quasi-compact and quasi-separated has a compactification;
* `nonempty_rhoData`: for composable separated morphisms of finite type `f : Z ⟶ Y`,
  `g : Y ⟶ X` with `X`, `Y` quasi-compact and quasi-separated, the data `RhoData f g` defining
  `ρ(f,g)` (GL26 Lemma 2.21, `lem:neeman186`) exist: compactifications of `f`, `g` and of
  `j₂ ∘ p₁`, which is separated (Stacks 03KR) and of finite type.

## Main results

* `nonempty_compactification`: Nagata's compactification theorem for algebraic spaces (Stacks 0F4D).
* `qcqs_compactification_space`: The compactifying space of a compactification over a quasi-compact
  and quasi-separated space is quasi-compact and quasi-separated.
* `nonempty_rhoData`: The data defining `ρ(f,g)` exist (GL26 `lem:neeman186`; [Nee23, Theorem
  1.8.6]).
* `isFiniteType_of_isNoethSepFpHom`: A 1-morphism of `(Sp/S)_{Noeth,sep,fp}` is of finite type.
* `nonempty_rhoData_of_isNoethSepFpHom`: The data defining `ρ(f,g)` exist for every composable pair
  of 1-morphisms of `(Sp/S)_{Noeth,sep,fp}`.

## References

* [Nee23] Construction 9.4, Theorem 1.8.6.
* [GL26] Lemma 2.21.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03KR, 0F4D.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Nagata's compactification theorem for algebraic spaces** (Stacks 0F4D), as used in GL26
`sec:duality_functors`: a separated morphism of finite type `f : Y ⟶ X` with `X` quasi-compact
and quasi-separated has a compactification `f = p ∘ j`. -/
theorem nonempty_compactification {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : AlgebraicSpace.IsQuasiSeparatedSpace X)
    (hsep : IsSeparated B S hS f.hom) (hft : IsFiniteType B S hS f.hom) :
    Nonempty (Compactification f) := by
  obtain ⟨Y', j, p, hY', hj, -, hp, hfac⟩ :=
    hasCompactification_of_isSeparated_of_isFiniteType B.contains_terminal Y.2 X.2 hXqc hXqs f.hom
      hsep hft
  exact ⟨{ space := ⟨Y', hY'⟩
           j := ObjectProperty.homMk j
           p := ObjectProperty.homMk p
           isOpenImmersion_j := hj
           isProper_p := hp
           fac := ObjectProperty.hom_ext _ hfac }⟩

/-- The compactifying space of a compactification over a quasi-compact and quasi-separated
space is quasi-compact and quasi-separated. -/
theorem qcqs_compactification_space {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (c : Compactification f) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : AlgebraicSpace.IsQuasiSeparatedSpace X) :
    IsQuasiCompactSpace B S hS c.space.1 ∧ AlgebraicSpace.IsQuasiSeparatedSpace c.space :=
  ⟨isQuasiCompactSpace_source_of_isQuasiCompact B S hS X.2 hXqc c.isProper_p.2.1.2,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS B.contains_terminal c.space.2 hXqs
      (isQuasiSeparated_of_isSeparated B S hS c.isProper_p.1)⟩

/-- **The data defining `ρ(f,g)` exist** (GL26 `lem:neeman186`; [Nee23, Theorem 1.8.6]): for
composable separated morphisms of finite type `f : Z ⟶ Y`, `g : Y ⟶ X` with `X`, `Y` quasi-compact
and quasi-separated, there are compactifications `f = p₁ ∘ j₁` with `j₁ : Z ⟶ Z'`,
`g = p₂ ∘ j₂` with `j₂ : Y ⟶ Y'`, and one of `j₂ ∘ p₁ : Z' ⟶ Y'` (Stacks 0F4D). -/
theorem nonempty_rhoData {Z Y X : AlgebraicSpaces B S hS} (f : Z ⟶ Y) (g : Y ⟶ X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : AlgebraicSpace.IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : AlgebraicSpace.IsQuasiSeparatedSpace X)
    (hfsep : IsSeparated B S hS f.hom) (hfft : IsFiniteType B S hS f.hom)
    (hgsep : IsSeparated B S hS g.hom) (hgft : IsFiniteType B S hS g.hom) :
    Nonempty (RhoData f g) := by
  obtain ⟨c₁⟩ := nonempty_compactification f hYqc hYqs hfsep hfft
  obtain ⟨c₂⟩ := nonempty_compactification g hXqc hXqs hgsep hgft
  have h₂ := qcqs_compactification_space c₂ hXqc hXqs
  have hj₂sep : IsSeparated B S hS c₂.j.hom :=
    isSeparated_of_isImmersion B S hS (isImmersion_of_isOpenImmersion B S hS c₂.isOpenImmersion_j)
  have hj₂ft : IsFiniteType B S hS c₂.j.hom :=
    ⟨isLocallyOfFiniteType_of_isEtale' B S hS _
        (isEtale_of_isOpenImmersion B S hS c₂.isOpenImmersion_j),
      isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal c₂.space.2 h₂.2 hYqc
        c₂.j.hom⟩
  obtain ⟨c₃⟩ := nonempty_compactification (c₁.p ≫ c₂.j) h₂.1 h₂.2
    (isSeparated_comp B S hS c₁.p.hom c₂.j.hom c₁.isProper_p.1 hj₂sep)
    (isFiniteType_comp B S hS c₁.space.2 Y.2 c₂.space.2 c₁.p.hom c₂.j.hom c₁.isProper_p.2.1
      hj₂ft)
  exact ⟨⟨c₁, c₂, c₃⟩⟩

/-- A 1-morphism of `(Sp/S)_{Noeth,sep,fp}` is of finite type. -/
theorem isFiniteType_of_isNoethSepFpHom {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsNoethSepFpHom f) : IsFiniteType B S hS f.hom :=
  ⟨isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf.finitePresentation.1,
    hf.finitePresentation.2.1⟩

/-- **The data defining `ρ(f,g)` exist for every composable pair of 1-morphisms of
`(Sp/S)_{Noeth,sep,fp}`** (`nonempty_rhoData`). -/
theorem nonempty_rhoData_of_isNoethSepFpHom {Z Y X : AlgebraicSpaces B S hS} {f : Z ⟶ Y}
    {g : Y ⟶ X} (hf : IsNoethSepFpHom f) (hg : IsNoethSepFpHom g) :
    Nonempty (RhoData f g) :=
  nonempty_rhoData f g hf.noetherian_target.1 hf.noetherian_target.2.1
    hg.noetherian_target.1 hg.noetherian_target.2.1 hf.separated
    (isFiniteType_of_isNoethSepFpHom hf) hg.separated (isFiniteType_of_isNoethSepFpHom hg)

end FourierMukai.Duality

#print axioms FourierMukai.Duality.nonempty_compactification
#print axioms FourierMukai.Duality.nonempty_rhoData
#print axioms FourierMukai.Duality.isFiniteType_of_isNoethSepFpHom
#print axioms FourierMukai.Duality.nonempty_rhoData_of_isNoethSepFpHom
