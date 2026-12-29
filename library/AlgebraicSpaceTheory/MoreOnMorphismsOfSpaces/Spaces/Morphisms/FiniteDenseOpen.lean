/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/FiniteDenseOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import Preliminaries.Tags.StacksAttribute
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FiniteProperQuasiFinite
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Morphisms.RelativeDimensionDenseOpen
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionQuasiFinite

/-!
# Extending finiteness from a dense open subspace

A flat proper morphism of algebraic spaces which is finite over a dense open subspace of its
target is finite, provided it is locally of finite presentation or the open immersion is
quasi-compact.

## Implementation notes

Finiteness is turned into a relative-dimension statement in both directions. A finite morphism
is locally quasi-finite (Stacks 04NY), and a morphism locally of finite type is locally
quasi-finite exactly when its relative dimension vanishes at every point of its source (Stacks
04NV); so the hypothesis over the dense open subspace says that the restricted morphism has
relative dimension `≤ 0`. Stacks 0878 extends that bound from the dense open subspace to the
whole target, under the same disjunctive hypothesis, and Stacks 04NV reads the extended bound
back as local quasi-finiteness of `f`. A proper locally quasi-finite morphism is finite, which
is the implication (2) ⇒ (1) of Stacks 0A4X.

This is the argument of the source, whose first two steps are exactly Stacks 0878 and Stacks
04NV. The source finishes by using representability to reduce to the case of schemes, Stacks
0B48; here the algebraic-space statement that a proper locally quasi-finite morphism is finite
is already available, so no reduction is needed.

Being locally of finite type, which both applications of Stacks 04NV need, is not an extra
hypothesis: it is part of properness. For the restricted morphism it is the base change of that
along the open immersion, Stacks 03XH.

## References

* [Stacks Project, Tag 0B4J](https://stacks.math.columbia.edu/tag/0B4J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for pullbacks of presheaves on the big fppf site
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
local instance hasPullbacks_presheaf_FiniteDenseOpen :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

/-- Shortcut for a single pullback of presheaves on the big fppf site over `S`. -/
local instance (priority := high) hasPullback_presheaf_FiniteDenseOpen
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-- A morphism of algebraic spaces over `S` which is locally of finite type and of relative
dimension `≤ 0` is locally quasi-finite.

This is the conclusion of Stacks 0878 in the form the final step of Stacks 0B4J consumes. -/
theorem isLocallyQuasiFinite_of_hasRelativeDimensionLE_zero (f : X ⟶ Y)
    (hlft : IsLocallyOfFiniteType B S hS f)
    (hdim : HasRelativeDimensionLE 0 B S hS f) :
    IsLocallyQuasiFinite B S hS f :=
  (isLocallyQuasiFinite_iff_forall_hasRelativeDimensionAt_zero B S hS f hlft).2 fun x ↦ by
    obtain ⟨e, he, h⟩ := hdim x
    rw [Nat.le_zero.mp he] at h
    simpa using h

end AlgebraicGeometry.Space

end
