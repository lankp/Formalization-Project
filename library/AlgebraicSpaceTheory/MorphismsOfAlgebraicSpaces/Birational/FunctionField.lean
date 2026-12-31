/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Defs
public import Preliminaries.Tags.Attribute
public import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Schemes
import SchemeTheory.MorphismsOfSchemes.Birational.IntegralSchemes

/-!
# Birational morphisms and function fields

A proper morphism of integral Noetherian schemes that induces an isomorphism of function fields is
birational: an isomorphism over a dense open subset with dense inverse image.

## Main results

* `DCAG.AlgebraicSpace.isBirationalHom_schemeSpaceMap_of_bijective_functionFieldMap`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 10.12.
* [Stacks Project, Tag 01RO](https://stacks.math.columbia.edu/tag/01RO)

## Tags

birational morphism, function field
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {V T : BigFppfOver B S hS}

/-- **Lemma 10.12** (`lem:klt-models-birational`): a proper morphism of integral Noetherian schemes
that maps the generic point to the generic point and induces an isomorphism of function fields is
birational.

Source statement: "Let $\psi\colon V \to T$ be a proper morphism of integral Noetherian schemes.
Suppose that $\psi$ maps the generic point of $V$ to the generic point of $T$ and induces an
isomorphism of function fields. Then $\psi$ is birational (see \Cref{def:birational-morphism})."

A morphism of integral schemes is dominant if and only if it maps the generic point to the generic
point (`AlgebraicGeometry.map_genericPoint_of_isDominant`).  The scheme `V` is Noetherian because it
is proper over `T`.  That `ψ` is birational in the sense of [Stacks, Tag 01RO] is AxiomMath's
`AlgebraicGeometry.isBirational_of_bijective_functionFieldMap`. -/
@[paper Lan26m "lem:klt-models-birational"]
theorem isBirationalHom_schemeSpaceMap_of_bijective_functionFieldMap (ψ : V ⟶ T)
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsIntegral ((BigFppfOver.toScheme B S hS).obj V)]
    [_root_.AlgebraicGeometry.IsIntegral ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map ψ)]
    [IsDominant ((BigFppfOver.toScheme B S hS).map ψ)]
    (h : Function.Bijective (functionFieldMap ((BigFppfOver.toScheme B S hS).map ψ))) :
    IsBirationalHom (schemeSpaceMap ψ) :=
  (isBirationalHom_schemeSpaceMap_iff ψ).2 (isBirational_of_bijective_functionFieldMap _ h)

end DCAG.AlgebraicSpace
