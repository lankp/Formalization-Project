/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Birational.Defs
public import FourierMukai.DirectImageLocalization.Defs
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace

/-!
# Rational singularities

A scheme has rational singularities if it is normal and has a proper birational morphism
`h : V ⟶ T` from a regular scheme with `𝒪_T ≅ Rh_*𝒪_V`.  An algebraic space has rational
singularities if it has a surjective étale morphism from a Noetherian scheme with rational
singularities.

## Main definitions

* `FourierMukai.DirectImageLocalization.HasRationalSingularitiesScheme`: schemes with rational
  singularities.
* `FourierMukai.DirectImageLocalization.HasRationalSingularitiesSpace`: algebraic spaces with
  rational singularities.

## Implementation notes

The scheme `T` is an object of the big fppf site, and `h` is a morphism of the site.  Taking `V` in
the site loses nothing: a scheme proper over a scheme of the site is isomorphic to one of the site
(`AlgebraicGeometry.Space.exists_siteObject_iso_of_isProper`).  The étale cover of an algebraic
space is also a scheme of the site; a Noetherian scheme étale over a scheme of the site is
isomorphic to one of the site (`AlgebraicGeometry.Space.exists_siteObject_iso_of_etale`).

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 8.16.

## Tags

rational singularities, resolution of singularities
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Definition 8.16** (`def:rational`) for schemes: the scheme `T` has **rational singularities**
if it is normal and there is a proper birational morphism `h : V ⟶ T` from a regular scheme with
`𝒪_T ≅ Rh_*𝒪_V`.

Source statement: "Let $X$ be a quasi-excellent Noetherian scheme over $\mathbb{Q}$. We say that $X$
has \textbf{rational singularities} if $X$ is normal and there exists a proper birational morphism
$h\colon \widetilde{X} \to X$ with $\widetilde{X}$ a regular scheme and
$\mathcal{O}_X \cong \mathbf{R}h_\ast\mathcal{O}_{\widetilde{X}}$. A quasi-excellent Noetherian
local $\mathbb{Q}$-algebra $A$ has rational singularities if $\operatorname{Spec}(A)$ has rational
singularities."

That `T` is quasi-excellent, Noetherian and over `ℚ` are hypotheses of the results on this notion
(`AlgebraicGeometry.IsQuasiExcellentScheme`, `AlgebraicGeometry.IsNoetherian` and
`FourierMukai.AlgebraicSpace.IsOverRat`).  For a local ring see
`FourierMukai.DirectImageLocalization.HasRationalSingularitiesRing`.  That `V` is a scheme of the
site is no restriction (`AlgebraicGeometry.Space.exists_siteObject_iso_of_isProper`). -/
@[paper Lan26m "def:rational" "(schemes)"]
def HasRationalSingularitiesScheme (T : BigFppfOver B S hS) : Prop :=
  _root_.AlgebraicGeometry.IsNormal ((BigFppfOver.toScheme B S hS).obj T) ∧
    ∃ (V : BigFppfOver B S hS) (h : V ⟶ T), IsRegular ((BigFppfOver.toScheme B S hS).obj V) ∧
      IsProper ((BigFppfOver.toScheme B S hS).map h) ∧ IsBirationalHom (schemeSpaceMap h) ∧
      IsStructureUnitIso (schemeSpaceMap h)

/-- **Definition 8.16** (`def:rational`) for algebraic spaces: the algebraic space `X` has
**rational singularities** if there is a surjective étale morphism to `X` from a Noetherian scheme
with rational singularities.

Source statement: "Let $X$ be a quasi-excellent Noetherian algebraic space over $\mathbb{Q}$. We say
that $X$ has \textbf{rational singularities} if there exists a surjective \'{e}tale morphism
$X_0 \to X$ from a Noetherian scheme $X_0$ which has rational singularities."

That `X` is quasi-excellent, Noetherian and over `ℚ` are hypotheses of the results on this notion
(`FourierMukai.AlgebraicSpace.IsQuasiExcellentSpace`,
`FourierMukai.AlgebraicSpace.IsNoetherianSpace` and `FourierMukai.AlgebraicSpace.IsOverRat`).  The
étale cover is a scheme of the site. -/
@[paper Lan26m "def:rational" "(algebraic spaces)"]
def HasRationalSingularitiesSpace (X : AlgebraicSpaces B S hS) : Prop :=
  ∃ (T : BigFppfOver B S hS) (c : Space.yonedaSpace B S hS T ⟶ X),
    _root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T) ∧
      Space.IsSurjective B S hS c.hom ∧ Space.IsEtale B S hS c.hom ∧
      HasRationalSingularitiesScheme T

end FourierMukai.DirectImageLocalization
