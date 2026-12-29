/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.Properties.ExcellentCriteria

/-!
# The definition of quasi-excellent algebraic spaces

An algebraic space is quasi-excellent if it has a surjective étale morphism from a quasi-excellent
scheme.  The API is in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Regularity/QuasiExcellent.lean`.

## Main definitions

* `DCAG.AlgebraicSpace.IsQuasiExcellentSpace`: quasi-excellent algebraic spaces.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Definition 3.12.
* [Stacks] The Stacks Project, Tags 03E6 and 0HA7.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Definition 3.12** (`def:quasi_excellent_space`): an algebraic space `X` is **quasi-excellent**
if there is a surjective étale morphism to `X` from a quasi-excellent scheme.

Source statement: "Let $X$ be an algebraic space. We say that $X$ is \textbf{quasi-excellent} if
there exists an \'{e}tale surjective morphism to $X$ from a quasi-excellent scheme." -/
@[paper Lan26g "def:quasi_excellent_space"]
def IsQuasiExcellentSpace (X : AlgebraicSpaces B S hS) : Prop :=
  HasEtaleLocalProperty B S hS X.1 IsQuasiExcellentScheme

end DCAG.AlgebraicSpace
