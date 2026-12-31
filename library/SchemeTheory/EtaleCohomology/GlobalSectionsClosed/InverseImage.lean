/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/GlobalSectionsClosed/InverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Base change of étale schemes

## Main definitions

* `DCAG.EtaleCohomology.smallEtaleBaseChange`: the functor `W ↦ W ×_Y X` for `X ⟶ Y`.

## References

* [Stacks Project, Tag 04I1](https://stacks.math.columbia.edu/tag/04I1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.EtaleCohomology

/-- Base change `W ↦ W ×_Y X` along `f : X ⟶ Y`, from étale `Y`-schemes to étale `X`-schemes. -/
@[stacks 04I1]
def smallEtaleBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y) : Y.Etale ⥤ X.Etale :=
  letI : MorphismProperty.HasPullbacksAlong
      (@Etale : MorphismProperty Scheme.{u}) f := ⟨fun _ _ ↦ inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong
      (@Etale : MorphismProperty Scheme.{u}) f :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{u}) ⊤ f

end DCAG.EtaleCohomology
