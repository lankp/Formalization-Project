/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Defs
public import FourierMukai.Tags.Attribute

/-!
# Birational morphisms of algebraic spaces

## Main definitions

* `FourierMukai.AlgebraicSpace.IsBirationalHom`: a morphism of algebraic spaces which is an
  isomorphism over a dense open subspace whose inverse image is dense.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 8.2.

## Tags

algebraic space, birational morphism
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- **Definition 8.2** (`def:birational-morphism`).  A morphism $f \colon Y \to X$ of algebraic
spaces is *birational* if there is a dense open subspace $U \subseteq X$ such that
$|f|^{-1}(|U|)$ is dense in $|Y|$ and the restriction $Y \times_X U \to U$ is an isomorphism.

Source statement: A proper morphism $h \colon \widetilde{X} \to X$ of Noetherian algebraic spaces is
birational if there exists a dense open subspace $U \subseteq X$ such that $|h|^{-1}(|U|)$ is
dense in $|\widetilde{X}|$ and the restriction $\widetilde{X} \times_X U \to U$ of $h$ is an
isomorphism.

The definition is made for every morphism; the results on it assume that the morphism is proper and
that the spaces are Noetherian where this is needed. -/
@[paper Lan26m "def:birational-morphism"]
def IsBirationalHom (f : Y ⟶ X) : Prop :=
  ∃ U : Subfunctor X.1, IsOpenSubspace B S hS U ∧
    Dense (Set.range (pointsMap B S hS U.toFunctor U.ι) : Set (Pts X)) ∧
    Dense (ptsMap f ⁻¹' Set.range (pointsMap B S hS U.toFunctor U.ι)) ∧
    IsIso (pullback.snd f.hom U.ι)

end FourierMukai.AlgebraicSpace
