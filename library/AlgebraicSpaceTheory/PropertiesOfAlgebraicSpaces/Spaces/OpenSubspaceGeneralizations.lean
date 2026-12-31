/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenSubspaceGeneralizations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology

/-!
# Open immersions are immersions

## Main results

* `AlgebraicGeometry.Space.isImmersion_of_isOpenImmersion`: an open immersion of algebraic spaces is
  an immersion.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- An open immersion of schemes is an immersion. -/
private theorem isOpenImmersion_le_isImmersion :
    (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u}) ≤
      (@AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u}) :=
  fun _ _ f (_ : AlgebraicGeometry.IsOpenImmersion f) ↦ inferInstance

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open immersion of algebraic spaces is an immersion. -/
theorem isImmersion_of_isOpenImmersion {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (hf : IsOpenImmersion B S hS f) : IsImmersion B S hS f :=
  MorphismProperty.relative_monotone
    (MorphismProperty.monotone_inverseImage _ isOpenImmersion_le_isImmersion) _ hf

end AlgebraicGeometry.Space

end
