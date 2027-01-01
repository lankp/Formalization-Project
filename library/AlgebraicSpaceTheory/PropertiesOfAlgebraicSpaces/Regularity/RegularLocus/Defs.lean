/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RegularLocalRings
public import Preliminaries.Tags.Attribute

/-!
# The definitions of the regular locus and of the conditions J-0, J-1 and J-2

The regular locus of an algebraic space `X` is the set of points of `|X|` at which `X` is regular.
The conditions J-0, J-1 and J-2 ask that it contains a nonempty open subset, that it is open, and
that the regular locus of every scheme locally of finite presentation over `X` is open.  The API is
in `library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Regularity/RegularLocus.lean` and
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Regularity/JConditions.lean`.

## Main definitions

* `DCAG.AlgebraicSpace.regularLocus`: the points at which an algebraic space is regular.
* `DCAG.AlgebraicSpace.IsJ0`, `DCAG.AlgebraicSpace.IsJ1`, `DCAG.AlgebraicSpace.IsJ2`: the regular
  locus contains a nonempty open subset; it is open; it is open for every scheme locally of finite
  presentation over `X` (Definition 3.4).

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Definition 3.4.
* [Stacks] The Stacks Project, Tags 0AH9 and 07R3.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The **regular locus** `reg(X)`: the points of `|X|` at which `X` is regular
([Stacks, Tag 0AH9]). -/
def regularLocus (X : AlgebraicSpaces B S hS) : Set (Pts X) :=
  {p | IsRegularAt B S hS X.1 p}

/-- **Definition 3.4** (`def:J_conditions`), J-0: the regular locus of `X` contains a nonempty open
subset of `|X|`.

Source statement: Let $X$ be a locally Noetherian algebraic space. […] We say that $X$ is
(1) $J$-0 if the regular locus $\operatorname{reg}(X)$ contains a nonempty open; […]

The definition is made for every algebraic space `X`; the results assume `X` locally Noetherian. -/
@[paper Lan26g "def:J_conditions" "(J-0)"]
def IsJ0 (X : AlgebraicSpaces B S hS) : Prop :=
  ∃ V : Set (Pts X), IsOpen V ∧ V.Nonempty ∧ V ⊆ regularLocus X

/-- **Definition 3.4** (`def:J_conditions`), J-1: the regular locus of `X` is open.

Source statement: Let $X$ be a locally Noetherian algebraic space. […] We say that $X$ is […]
(2) $J$-1 if the regular locus $\operatorname{reg}(X)$ is open; […]

The definition is made for every algebraic space `X`; the results assume `X` locally Noetherian. -/
@[paper Lan26g "def:J_conditions" "(J-1)"]
def IsJ1 (X : AlgebraicSpaces B S hS) : Prop :=
  IsOpen (regularLocus X)

/-- **Definition 3.4** (`def:J_conditions`), J-2: the regular locus of every scheme locally of
finite presentation over `X` is open.

Source statement: Let $X$ be a locally Noetherian algebraic space. […] We say that $X$ is […] (3)
$J$-2 if for every morphism $Y\to X$ which is locally of finite presentation from a scheme $Y$, the
regular locus $\operatorname{reg}(Y)$ is open.

The schemes `Y` are those of the site `B` over `S`.  The condition is local on `Y`: the regular
locus of `Y` is open if and only if that of each member of an open covering of `Y` is.  The
definition is made for every algebraic space `X`; the results assume `X` locally Noetherian. -/
@[paper Lan26g "def:J_conditions" "(J-2)"]
def IsJ2 (X : AlgebraicSpaces B S hS) : Prop :=
  ∀ (T : BigFppfOver B S hS) (f : AlgebraicGeometry.yonedaSpace B S hS T ⟶ X),
    IsLocallyOfFinitePresentationHom f →
      IsOpen (regularLocus (AlgebraicGeometry.yonedaSpace B S hS T))

end DCAG.AlgebraicSpace
