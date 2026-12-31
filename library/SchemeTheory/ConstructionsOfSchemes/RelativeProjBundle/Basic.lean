/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjBundle/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.Descent
public import SchemeTheory.ConstructionsOfSchemes.SymmetricFree.Presentation

/-!
# The projective bundle of a quasi-coherent module

## Main definitions

* `DCAG.RelativeProj.projectiveBundle`: the scheme `𝐏(F) = Proj_X(Sym(F))`.
* `DCAG.RelativeProj.projectiveBundleToBase`: the projection `𝐏(F) ⟶ X`.

## Implementation notes

Both are `abbrev`s, so that the results on the relative `Proj` of a graded algebra apply.

## References

* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

/-- The projective bundle `𝐏(F) = Proj_X(Sym(F))` of a quasi-coherent module `F`. -/
@[stacks 01OB "the projective bundle and its projection", ega "II 4.1.1" "P(E) itself"]
abbrev projectiveBundle (X : Scheme.{u}) (F : X.Modules) [F.IsQuasicoherent] : Scheme.{u} :=
  (symmetricSituationOfQuasicoherent X F).relativeProj

/-- The projection `𝐏(F) ⟶ X` of a projective bundle. -/
@[stacks 01OB "the projective bundle and its projection", ega "II 4.1.1" "projection to Y"]
abbrev projectiveBundleToBase (X : Scheme.{u}) (F : X.Modules) [F.IsQuasicoherent] :
    projectiveBundle X F ⟶ X :=
  (symmetricSituationOfQuasicoherent X F).relativeProjToBase

end DCAG.RelativeProj
