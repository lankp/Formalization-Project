/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/QuasiProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Cover.Open
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic

/-!
# Quasi-projective morphisms

`AlgebraicGeometry.IsQuasiProjective` — finite type together with a relatively ample invertible
sheaf — is the first of the three notions of [Stacks, Tag 01VW] and is defined in
`SchemeTheory.MorphismsOfSchemes.QuasiProjective.Basic`. This file adds the other two: the
*H-quasi-projective* condition, a quasi-compact immersion into relative projective space over
the base, and *local* quasi-projectivity, tested after restricting over an open cover of the
base.

## Main definitions

* `AlgebraicGeometry.IsHQuasiProjective`: a quasi-compact immersion into projective space over
  the base, compatible with the structure morphisms.

## Implementation notes

An open-cover restriction is the pullback along the corresponding open immersion. Both
predicates are transparent abbreviations, so clients can use their defining existential and
conjunction data directly without an unfolding lemma.

Projective space over a base is `AlgebraicGeometry.projectiveSpaceOver` (Tag 01NF).

## References

* [EGA II, Definition 5.3.1]
* [H, page 103]
* [Stacks Project, Tag 01VW](https://stacks.math.columbia.edu/tag/01VW)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 01VW.** A quasi-compact immersion into relative
finite-dimensional projective space.  This is `DCAG.HProjective.IsHQuasiProjective`, which
states the same thing with the structure morphism of `ℙⁿ_S` spelled `↘`. -/
@[stacks 01VW "H-quasi-projective"]
abbrev IsHQuasiProjective {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  DCAG.HProjective.IsHQuasiProjective f

end AlgebraicGeometry

end
