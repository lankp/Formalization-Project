/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HProjectiveProper/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace
public import SchemeTheory.Varieties.AmpleCurve.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# H-projective morphisms are proper, and a curve is not both affine and H-projective

A morphism `f : X ⟶ S` is *H-projective* when it factors as a closed immersion
`i : X ⟶ ℙⁿ_S` followed by the structure morphism of relative projective space, for some `n`.
Such an `f` is proper, and a curve over a field is never both affine and H-projective over that
field. H-projectivity is expressed by the data `i`, `IsClosedImmersion i` and
`i ≫ (ℙⁿ_S ↘ S) = f`.

## Main results

* `AlgebraicGeometry.projectiveSpaceOver_isProper`: `ℙⁿ_S ⟶ S` is proper.

## References

* [Stacks Project, Tag 0A27](https://stacks.math.columbia.edu/tag/0A27)
* [Stacks Project, Tag 01WC](https://stacks.math.columbia.edu/tag/01WC)
* [Stacks Project, Tag 0BCL](https://stacks.math.columbia.edu/tag/0BCL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (n : ℕ) (S : Scheme.{u})

/-- Relative projective space `AlgebraicGeometry.projectiveSpaceOver n S` is proper over `S`. -/
public instance projectiveSpaceOver_isProper : IsProper (projectiveSpaceOver n S ↘ S) :=
  ProjectiveSpace.instIsProperOver n S

end AlgebraicGeometry

end
