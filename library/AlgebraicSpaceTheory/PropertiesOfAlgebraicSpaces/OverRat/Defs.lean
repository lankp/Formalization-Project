/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms

/-!
# Algebraic spaces over the rational numbers: definition

An algebraic space is *over* `ℚ` if its structure sheaf is a sheaf of `ℚ`-algebras.  A ring has at
most one structure of a `ℚ`-algebra, and it has one if and only if every positive integer is
invertible in it; so the condition is a property of the sections of the structure sheaf.  Nothing is
asked of the base scheme.

## Main definitions

* `DCAG.AlgebraicSpace.IsOverRat`: an algebraic space over `ℚ`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Section 2.

## Tags

algebraic space, characteristic zero, rational numbers
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The algebraic space `X` is over `ℚ`: its structure sheaf is a sheaf of `ℚ`-algebras, that is,
every positive integer is invertible in the ring of functions on `U`, for every étale morphism
`U ⟶ X` from a scheme ([Lan26m, Section 2]). -/
def IsOverRat (X : AlgebraicSpaces B S hS) : Prop :=
  ∀ (U : BigFppfOver B S hS) (a : yonedaSpace B S hS U ⟶ X), Space.IsEtale B S hS a.hom →
    ∀ n : ℕ, 0 < n → IsUnit (n : Γ((BigFppfOver.toScheme B S hS).obj U, ⊤))

end DCAG.AlgebraicSpace
