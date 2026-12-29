/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FieldFibreConditions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibre
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import Mathlib.Topology.KrullDimension
public import Preliminaries.Tags.StacksAttribute

/-!
# Eight conditions on a fibre of a morphism of algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` which is locally of finite
type, let `p` be a field-valued point of `Y` with field of definition `k`, and let `y` be the point
of `|Y|` it represents. [Stacks, Tag 0ACK](https://stacks.math.columbia.edu/tag/0ACK) compares
eight conditions on the fibre of `f` above `y`: four about the set-theoretic fibre
`F = f^{-1}({y}) ⊂ |X|` and the point set of the field fibre `X_k = Spec(k) ×_Y X`, two about their
dimensions, one about the dimension of `X_k` as an algebraic space, and one about quasi-finiteness
of `f` above `y`.

Here `F` carries the topology induced from the point topology of `|X|`, and the dimension of a
topological space is `topologicalKrullDim`, under which the empty space has dimension `⊥`; so
discreteness implies dimension zero only for a nonempty fibre.

## Main definitions

* `AlgebraicGeometry.Space.IsDiscreteFieldFibrePoints` is condition (5): `|X_k|` is discrete.
* `AlgebraicGeometry.Space.IsQuasiFiniteAboveFieldValuedPoint` is condition (8): `f` is
  quasi-finite at every point of `|X|` above `y`.

Conditions (1) and (4), finiteness of `F` and of `|X_k|`, are the conclusion and the hypothesis of
`AlgebraicGeometry.Space.finite_setFibre_of_finite_fieldFibre`.

## References

* [Stacks Project, Tag 0ACK](https://stacks.math.columbia.edu/tag/0ACK)
* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
* [Stacks Project, Tag 03XJ](https://stacks.math.columbia.edu/tag/03XJ)
* [Stacks Project, Tag 04N6](https://stacks.math.columbia.edu/tag/04N6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Conditions (2), (3), (5) and (6): the two fibres as topological spaces -/

/-- The point set of the field fibre `X_k` is a discrete topological space. -/
@[stacks 0ACK "condition (5)"]
def IsDiscreteFieldFibrePoints (f : X ⟶ Y) (p : FieldValuedPoint B S hS Y) : Prop :=
  DiscreteTopology (points B S hS (fieldFibre B S hS f p))

/-! ### Condition (8): quasi-finiteness above the point -/

/-- The morphism `f` is quasi-finite, in the sense of part (2) of Tag 03XJ, at every point of `|X|`
lying above the point of `|Y|` represented by `p`. -/
@[stacks 0ACK "condition (8)"]
def IsQuasiFiniteAboveFieldValuedPoint (f : X ⟶ Y) (p : FieldValuedPoint B S hS Y) : Prop :=
  ∀ x ∈ setFibre B S hS f p, IsQuasiFiniteAt B S hS f x

/-! ### An introduction rule for condition (8) -/

/-- A locally quasi-finite morphism out of an algebraic space is quasi-finite at every point of its
source. -/
theorem isQuasiFiniteAt_of_isLocallyQuasiFinite (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ Y}
    (hf : IsLocallyQuasiFinite B S hS f) (x : points B S hS X) :
    IsQuasiFiniteAt B S hS f x := by
  have hiso : IsIso (Subfunctor.ι (⊤ : Subfunctor X)) := inferInstance
  refine ⟨⊤, isOpenSubspace_top hX,
    pointsMap B S hS X (inv (Subfunctor.ι (⊤ : Subfunctor X))) x, ?_, ?_⟩
  · rw [← Function.comp_apply (f := pointsMap B S hS _ (Subfunctor.ι (⊤ : Subfunctor X))),
      ← pointsMap_comp, IsIso.inv_hom_id, pointsMap_id, id_eq]
  · intro U V a b h ha hb hsq
    refine hf U V (a ≫ Subfunctor.ι (⊤ : Subfunctor X)) b h ?_ hb ?_
    · exact MorphismProperty.RespectsIso.postcomp _ _ a ha
    · rw [Category.assoc]
      exact hsq

end AlgebraicGeometry.Space

end
