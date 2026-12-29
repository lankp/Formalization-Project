/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AlgebraImageSurjective/Inputs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AlgebraImageSurjective.Algebra
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.Directedness

/-!
# Input 2 of [Stacks, Tag 05JT] is discharged

`library/SchemeTheory/PropertiesOfSchemes/FiniteTypeSubalgebraJoin/Directedness.lean` reduces both
assertions of [Stacks, Tag 05JT] to three named inputs.  This file discharges the second of
them, `DCAG.AlgebraicGeometry.FiniteTypeSubalgebras.ImageIsLocallySurjective`, from
`DCAG.AlgebraImageSurjective.isLocallySurjective_factorThruImage_algebraSheaf`, and records
what that alone buys: **nonemptiness of the finite type quasi-coherent subalgebras of a
quasi-coherent algebra sheaf now needs only Input 1.**

Nonemptiness is the one consumer of the three that does not touch the coproduct.  Its witness is
the image of the initial algebra sheaf `𝒪_X`, whose structure morphism is an identity, so there
is no tensor product to identify and Input 3 does not
appear.  The two directedness and colimit consumers still carry Input 1 and Input 3.

## Main results

* `DCAG.AlgebraImageSurjective.imageIsLocallySurjective`: **Input 2, discharged**, with no
  hypothesis on `X` whatsoever.

## Implementation notes

The three inputs are `Prop`-valued definitions universally quantified over the morphism, so each
discharge is a `fun` abstraction over the quantifiers followed by the corresponding theorem.
`ImageIsLocallySurjective` quantifies over the two algebra sheaves *explicitly* while
`isLocallySurjective_factorThruImage_algebraSheaf` takes them implicitly, which is why the
discharge is written with two `_` binders rather than as a bare name.

**No stacks attribute is attached.**  No assertion of [Stacks, Tag 05JT] is proved
unconditionally here: Input 1 remains a hypothesis of every statement below except the discharge
of Input 2 itself, and Input 3 remains a hypothesis of the directedness and colimit statements.

## References

* [Stacks Project, Tag 05JT](https://stacks.math.columbia.edu/tag/05JT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.RelativeSpec
open DCAG.AlgebraicGeometry.FiniteTypeSubalgebras

universe u

namespace DCAG.AlgebraImageSurjective

/-- **Input 2 of [Stacks, Tag 05JT], discharged.**  The corestriction of a morphism of algebra
sheaves to its image is locally surjective, with no hypothesis on the scheme and none on the
algebra sheaves. -/
theorem imageIsLocallySurjective (X : Scheme.{u}) : ImageIsLocallySurjective X :=
  fun _ _ φ => isLocallySurjective_factorThruImage_algebraSheaf φ

end DCAG.AlgebraImageSurjective
