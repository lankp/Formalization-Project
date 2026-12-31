/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Order.KrullDimension
public import Mathlib.Topology.Sets.Closeds
public import Preliminaries.Tags.Attribute

/-!
# The isomorphism locus and the exceptional locus of a morphism

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.isoOpen`: the largest open subset $U_h$ of the target over which `h`
  is an isomorphism.
* `AlgebraicGeometry.Scheme.Hom.exceptionalLocus`: the exceptional locus $\operatorname{Exc}(h)$,
  the closed subset of the source above the complement of $U_h$.
* `AlgebraicGeometry.Scheme.Hom.IsExceptionalPoint`: the generic points of the `h`-exceptional prime
  divisors.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.4 (1) and
  Lemma 9.6.
* [Stacks Project, Tag 0BFP](https://stacks.math.columbia.edu/tag/0BFP)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {Y W : Scheme.{u}} (h : Y ⟶ W)

/-- The open subset $U_h$ of `W`: the largest one over which `h` is an isomorphism,
by `AlgebraicGeometry.Scheme.Hom.isGreatest_isoOpen` ([Lan26m, Definition 9.4 (1)]). -/
def isoOpen : W.Opens := sSup {U | IsIso (h ∣_ U)}

/-- **Definition 9.4 (1)** (`def:vanishing-morphisms`): the exceptional locus
$\operatorname{Exc}(h) = Y \setminus |h|^{-1}(U_h)$, a closed subset of `Y`.

Source statement: "Let $h\colon Y \to W$ be a proper birational morphism.  Denote by $U_h$ the
largest open subset of $W$ over which $h$ is an isomorphism.  The exceptional locus of $h$ is
$\operatorname{Exc}(h) := Y \setminus |h|^{-1}(U_h)$."

It is defined for every morphism.  Birational morphisms are `AlgebraicGeometry.IsBirational`
([Stacks, Tag 01RO]).  A proper morphism of Noetherian schemes is birational if and only if it is an
isomorphism over a dense open subset with dense inverse image, which is the definition of the print:
`AlgebraicGeometry.isBirational_iff_exists_dense_opens`. -/
@[paper Lan26m "def:vanishing-morphisms" "(1)"]
def exceptionalLocus : Closeds Y := (h ⁻¹ᵁ h.isoOpen).compl

/-- The point `y` is the generic point of an `h`-exceptional prime divisor: it has codimension one
and lies in the exceptional locus.  By
`AlgebraicGeometry.isExceptionalPoint_iff_forall_ne_strictTransform`, these prime divisors are the
ones which are not strict transforms, as [Lan26m, Lemma 9.6] defines them. -/
def IsExceptionalPoint (y : Y) : Prop := coheight y = 1 ∧ y ∈ h.exceptionalLocus

end AlgebraicGeometry.Scheme.Hom
