/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/FieldFibreTopologicalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Dimension
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableEtaleCover
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreQuasiFinite
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonablePermanence
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.DimensionFormula
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FibreDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactAffineMorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSurjection

/-!
# A morphism from a decent algebraic space is decent

## Main results

* `AlgebraicGeometry.Space.isDecent_of_isDecentSpace_source`: the statement above (Stacks 0ABX).

## References

* [Stacks Project, Tag 0ABT](https://stacks.math.columbia.edu/tag/0ABT)
* [Stacks Project, Tag 0ABX](https://stacks.math.columbia.edu/tag/0ABX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 0ABX**, the decent case.  A morphism from a decent algebraic space to an algebraic
space is decent. -/
@[stacks 0ABX "decent: a morphism whose source is decent is decent"]
theorem isDecent_of_isDecentSpace_source (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hdec : IsDecentSpace B S hS X) :
    IsDecent B S hS f := by
  intro T g
  have := hasBinaryProducts_of_hasTerminal_and_pullbacks (BigFppfOver B S hS)
  have hg : yoneda.relativelyRepresentable g :=
    Functor.relativelyRepresentable.of_diag hY.diagonal_representable g
  exact isDecentSpace_of_relativelyRepresentable B S hS
    (isAlgebraicSpace_pullback B S hS g f (isAlgebraicSpace_yoneda B S hS T) hX hY)
    (pullback.snd g f)
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback g f) hg) hdec

end AlgebraicGeometry.Space

end
