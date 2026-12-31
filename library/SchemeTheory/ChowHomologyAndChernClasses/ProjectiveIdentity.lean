/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/SplittingPrinciple/TowerProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceZero
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.HProjective

/-!
# The identity morphism is projective

## Main results

* `AlgebraicGeometry.isProjectiveMorphism_id`: the identity is H-projective: the inverse of
  `ℙ⁰_X ≅ X` is a closed immersion over `X`.
* `AlgebraicGeometry.isProjective_id`: the identity is projective (Stacks 01W8).

## References

* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
* [Stacks Project, Tag 01W9](https://stacks.math.columbia.edu/tag/01W9)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The identity is H-projective: the inverse of `ℙ⁰_X ≅ X` is a closed immersion over `X`. -/
theorem isProjectiveMorphism_id (X : Scheme.{u}) : IsProjectiveMorphism (𝟙 X) :=
  ⟨0, (projectiveSpaceOver.zeroIsoBase X).inv, inferInstance,
    projectiveSpaceOver.zeroIsoBase_inv_comp_over X⟩

/-- The identity morphism of a scheme is projective ([Stacks, Tag 01W8]). -/
theorem isProjective_id (X : Scheme.{u}) : IsProjective (𝟙 X) :=
  (isProjectiveMorphism_id X).isProjective

end AlgebraicGeometry
