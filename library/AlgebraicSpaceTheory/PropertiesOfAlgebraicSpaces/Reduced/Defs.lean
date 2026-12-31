/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Normal
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Descent.SchemeProperty.ReducedSmoothLocal

/-!
# Reduced and normal algebraic spaces

An algebraic space is reduced (normal) if it has a surjective étale morphism from a reduced
(normal) scheme.  Both properties are local in the étale topology, so every scheme étale over the
algebraic space is then reduced (normal).

## Main definitions

* `DCAG.AlgebraicSpace.IsReducedSpace`: reduced algebraic spaces.
* `DCAG.AlgebraicSpace.IsNormalSpace`: normal algebraic spaces.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Notation 8.1.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03E6, 03E7 and 03E8.

## Tags

algebraic space, reduced, normal
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Notation 8.1** (`not:birational-conventions`), reduced algebraic spaces: `X` is **reduced** if
there is a surjective étale morphism to `X` from a reduced scheme.  An abbreviation, so that
AxiomMath's results on étale-local properties apply to it.

Source statement: "A Noetherian algebraic space $X$ is \textbf{reduced} (resp.\ \textbf{normal}) if
the scheme $X_0$ is reduced (resp.\ normal) for one, equivalently every, surjective \'{e}tale
morphism $X_0 \to X$ from a scheme."

It is defined for every algebraic space.  That every such `X₀` is then reduced is
`isReducedSpace_iff_forall_etale`. -/
@[paper Lan26m "not:birational-conventions" "(reduced)"]
abbrev IsReducedSpace (X : AlgebraicSpaces B S hS) : Prop :=
  Space.HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsReduced T)

/-- **Notation 8.1** (`not:birational-conventions`), normal algebraic spaces: `X` is **normal** if
there is a surjective étale morphism to `X` from a normal scheme; AxiomMath's `Space.IsNormal`.  An
abbreviation, so that AxiomMath's results on it apply.

Source statement: "A Noetherian algebraic space $X$ is \textbf{reduced} (resp.\ \textbf{normal}) if
the scheme $X_0$ is reduced (resp.\ normal) for one, equivalently every, surjective \'{e}tale
morphism $X_0 \to X$ from a scheme."

It is defined for every algebraic space.  That every such `X₀` is then normal is
`isNormalSpace_iff_forall_etale`. -/
@[paper Lan26m "not:birational-conventions" "(normal)"]
abbrev IsNormalSpace (X : AlgebraicSpaces B S hS) : Prop :=
  Space.IsNormal B S hS X.1

end DCAG.AlgebraicSpace
