/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/EulerChar/BaseFieldInvariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.FieldExtension
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Invariance of the Euler characteristic under extension of the ground field

For an extension of fields `k'/k`, a scheme `X` proper over `k`, a coherent `𝒪_X`-module `ℱ`
and the pullback `ℱ'` of `ℱ` to the base change `X' = X_{k'}`, the Euler characteristics agree:
`χ(X, ℱ) = χ(X', ℱ')`.

## Implementation notes

The Euler characteristic is the alternating sum of the dimensions of the cohomology groups, so
it depends on no more than those dimensions; each of them is unchanged by the extension by
[Stacks, Tag 02KH] part (2) over a field, available here as
`AlgebraicGeometry.finrank_cohomologyOverField_baseChange_field`.

Properness of the base-changed structure morphism is stability of properness under base change,
and coherence of the pullback is [Stacks, Tag 0EBF]; the latter needs the base change to be
locally Noetherian, which comes from its being of finite type over a field. Both are passed to
`AlgebraicGeometry.eulerCharacteristic` explicitly, since neither is available to instance
search from the cartesian square alone.

## References

* [Stacks Project, Tag 08AB](https://stacks.math.columbia.edu/tag/08AB)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
* [Stacks Project, Tag 0EBF](https://stacks.math.columbia.edu/tag/0EBF)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] {X' X : Scheme.{u}}
  (g' : X' ⟶ X) (f' : X' ⟶ Spec (.of k')) (f : X ⟶ Spec (.of k))

/-- A base change of a proper morphism along an extension of the ground field is proper. -/
public theorem isProper_of_isPullback_specMapAlgebraMap
    (h : IsPullback g' f' f (specMapAlgebraMap k k')) [IsProper f] : IsProper f' :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsProper) h inferInstance

end AlgebraicGeometry

end
