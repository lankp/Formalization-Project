/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FinitePresentation/Diagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic

/-!
# Diagonals of morphisms locally of finite type

* `AlgebraicGeometry.locallyOfFinitePresentation_diagonal`: the diagonal of a morphism locally of
  finite type is locally of finite presentation.

## References

* [Stacks Project, Tag 0818](https://stacks.math.columbia.edu/tag/0818)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory Limits

universe u

/-- **Stacks 0818.** The diagonal of a morphism locally of finite type is locally of finite
presentation. -/
@[stacks 0818 "local finite-presentation assertion",
  ega "IV 17.4.1.2" "Delta loc. of fin. pres.",
  ega "IV 1.4.3.1"]
lemma locallyOfFinitePresentation_diagonal {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] : LocallyOfFinitePresentation (pullback.diagonal f) :=
  @locallyOfFinitePresentation_of_comp _ _ _ (pullback.diagonal f) (pullback.fst f f)
    (by simpa using (inferInstance : LocallyOfFinitePresentation (𝟙 X))) inferInstance

end AlgebraicGeometry
