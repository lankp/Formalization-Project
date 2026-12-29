/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ClosedImmersionsPushforward/LiftingMorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections

/-!
# Lifting morphisms from a closed subscheme

For a closed immersion `Z ⟶ X`, a morphism over `Z` between the base changes of two schemes
étale over `X` is induced by a span over `X` whose left leg becomes an isomorphism after base
change to `Z`.

## Implementation notes

Base changes are represented by chosen categorical pullbacks. The isomorphism `e` records both
that the base change of the left leg is an isomorphism and the choice of its inverse; the two
displayed equalities say that its forward map is the canonical pullback map and that the given
morphism is induced by the right leg. We also record that `W` is étale over `X`; this follows
from the construction as an open subscheme of `U ×_X U'` and is needed when the result is
applied to the category of étale neighbourhoods.

The span is built from the graph of the given morphism: it is a section of an étale morphism,
hence an open immersion, and the corresponding open subscheme of the fibre product over `Z`
extends to an open subscheme of the fibre product over `X`, which is the required `W`.

## References

* [Stacks Project, Tag 04FV](https://stacks.math.columbia.edu/tag/04FV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- An open subset of a closed subscheme is the preimage of an open subset of the ambient
scheme. -/
public lemma exists_open_extension_of_closedImmersion {A B : Scheme.{u}}
    (j : A ⟶ B) [IsClosedImmersion j] (V : A.Opens) :
    ∃ W : B.Opens, j ⁻¹ᵁ W = V := by
  obtain ⟨W, hW, hpre⟩ := j.isClosedEmbedding.isInducing.isOpen_iff.mp V.2
  refine ⟨⟨W, hW⟩, ?_⟩
  ext x
  exact Set.ext_iff.mp hpre x

end AlgebraicGeometry
