/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/FieldFibreTopologicalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Dimension
public import SchemeTheory.Descent.EtaleLocal.QuasiFiniteLocalAtSource
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ConstructibleSets
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FibreDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.PointsOfFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.Topology.Separation.IsolatedPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibre
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoproductClopenSubspaces
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableEtaleCover
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonablePermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RepresentablePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.MonomorphicFieldRepresentative
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable

/-!
# The topological dimension of a field fibre at a point

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` which is locally of finite
type, let `p` be a field-valued point of `Y` with field of definition `k`, and let
`X_k = X ×_Y Spec k` be the field fibre. Among the eight conditions on a point `x̃` of `|X_k|`
compared by Stacks 0ACB, two are the ones this file is about:

* (4) the point space `|X_k|` has local Krull dimension zero at `x̃`;
* (5) `x̃` is isolated in `|X_k|`.

Condition (5) always implies condition (4), because an isolated point has a one-point open
neighbourhood. The converse is the one implication of Stacks 0ACB that needs a decency
hypothesis: it holds when `f` is a decent morphism, and therefore also when the source `X` is
a decent algebraic space.

## Main results

* `AlgebraicGeometry.Space.isDecent_of_isDecentSpace_source`: the decent case of Stacks 0ABX,
  a morphism whose source is a decent algebraic space is a decent morphism.

## Implementation notes

The field fibre `X_k` is the pullback of `f` along the morphism `Spec k ⟶ Y` presenting the
field-valued point, so it is a base change of `f` along a morphism out of a representable
presheaf and decency of `f` applies to it directly — up to the symmetry of the fibre product,
since `AlgebraicGeometry.Space.IsDecent` is stated for the pullback taken in the other order.

With `X_k` decent, Stacks 0A4J identifies the local Krull dimension of `|X_k|` at `x̃` with
the dimension of the algebraic space `X_k` at `x̃`, which is condition (7) of Stacks 0ACB;
conditions (7), (6) and (5) are already known to be equivalent, in
`StacksFrontier.AlgebraicGeometry.Spaces.Decent.IsolatedFibrePoint`. So condition (4) is
condition (7) for a decent morphism, and the implication (4) ⟹ (5) is a transport along that
identification rather than a new argument. The reverse implication is purely topological and
needs no hypothesis at all.

The decent case of Stacks 0ABX is proved here because it is the input the equivalence needs
and the repository carries only the weaker condition-(4)-of-Stacks-03JU forms of Stacks 0ABX,
in `StacksFrontier.AlgebraicGeometry.Spaces.Decent.RelativeConditions`. It is the source's own
argument: a morphism from a representable presheaf into an algebraic space is representable,
so the projection of a base change of `f` along it to the source `X` is representable, and
decency passes from the target of a representable morphism to its source by Stacks 0ABT.

## References

* [Stacks Project, Tag 0ACB](https://stacks.math.columbia.edu/tag/0ACB)
* [Stacks Project, Tag 0A4J](https://stacks.math.columbia.edu/tag/0A4J)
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

/- Instance search for pullbacks of presheaves on `BigFppfOver B S hS` times out under Lean
v4.35.0; supply the functor-category instance. -/
local instance (priority := high) : HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  functorCategoryHasLimitsOfShape

local instance (priority := high) {Y Z W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : Y ⟶ W)
    (g : Z ⟶ W) : HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit (cospan f g)

/-! ### Decency of the field fibre -/

/-- **Stacks 0ABX, the decent case.** A morphism of algebraic spaces over `S` whose source is
a decent algebraic space is a decent morphism.

A morphism `g : h_T ⟶ Y` out of a representable presheaf into an algebraic space is
representable, because the diagonal of `Y` is; hence so is the projection
`T ×_Y X ⟶ X` of its base change, and decency passes from the target of a representable
morphism to its source by Stacks 0ABT. -/
@[stacks 0ABX "decent: a morphism whose source is decent is decent"]
theorem isDecent_of_isDecentSpace_source (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hdec : IsDecentSpace B S hS X) :
    IsDecent B S hS f := by
  intro T g
  have : HasBinaryProducts (BigFppfOver B S hS) :=
    hasBinaryProducts_of_hasTerminal_and_pullbacks _
  have hg : yoneda.relativelyRepresentable g :=
    Functor.relativelyRepresentable.of_diag hY.diagonal_representable g
  exact isDecentSpace_of_relativelyRepresentable B S hS
    (isAlgebraicSpace_pullback B S hS g f (isAlgebraicSpace_yoneda B S hS T) hX hY)
    (pullback.snd g f)
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback g f) hg) hdec

end AlgebraicGeometry.Space

end
