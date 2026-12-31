/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperPermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Composition of proper morphisms

Morphisms of finite type and proper morphisms of algebraic spaces are stable under composition. The
source is not assumed to be an algebraic space.

## References

* [Stacks Project, Tag 03XG](https://stacks.math.columbia.edu/tag/03XG)
* [Stacks Project, Tag 04XY](https://stacks.math.columbia.edu/tag/04XY)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A composite of morphisms of finite type is of finite type. -/
@[stacks 03XG "finite type"]
theorem isFiniteType_comp' (f : X ⟶ Y) (g : Y ⟶ Z)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    (hf : IsFiniteType B S hS f) (hg : IsFiniteType B S hS g) :
    IsFiniteType B S hS (f ≫ g) :=
  ⟨isLocallyOfFiniteType_comp' B S hS f g hY hZ hf.1 hg.1,
    isQuasiCompact_comp B S hS hY hZ _ _ hf.2 hg.2⟩

/-- A composite of proper morphisms is proper. -/
@[stacks 04XY]
theorem isProper_comp' (f : X ⟶ Y) (g : Y ⟶ Z)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    (hf : IsProper B S hS f) (hg : IsProper B S hS g) :
    IsProper B S hS (f ≫ g) :=
  IsProper.mk' B S hS (isSeparated_comp B S hS f g hf.1 hg.1)
    (isFiniteType_comp' B S hS f g hY hZ hf.2.1 hg.2.1)
    (universallyClosed_comp B S hS hY hZ f g hf.2.2 hg.2.2)

end AlgebraicGeometry.Space

end
