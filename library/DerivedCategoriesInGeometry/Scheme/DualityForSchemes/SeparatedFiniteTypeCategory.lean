/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/SeparatedFiniteTypeCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Schemes separated and of finite type over a base

The schemes over `S` whose structure morphism is separated and of finite type form the category
`FTS S` of [Stacks, Tag 0F42].  The source assumes `S` Noetherian; this is assumed where it is
used.

## Main definitions

* `AlgebraicGeometry.isSeparatedFiniteType`: morphisms that are separated and of finite type.
* `AlgebraicGeometry.FTS`: the category.

## References

* [Stacks Project, Tag 0F42](https://stacks.math.columbia.edu/tag/0F42)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The morphisms of schemes that are separated and of finite type. -/
@[stacks 0F42 "the condition on the objects", sga "4 Vbis 5.3.1", sga "4 XVII 7.0.1"]
abbrev isSeparatedFiniteType : MorphismProperty Scheme.{u} :=
  @IsSeparated ⊓ @LocallyOfFiniteType ⊓ @QuasiCompact

/-- The category of schemes separated and of finite type over `S`, with all morphisms over `S`. -/
@[stacks 0F42 "the category", sga "4 Vbis 5.3.1"]
abbrev FTS (S : Scheme.{u}) : Type (u + 1) :=
  isSeparatedFiniteType.Over ⊤ S

namespace FTS

variable {S : Scheme.{u}}

/-- The structure morphism of an object of `FTS S` is separated. -/
instance isSeparated_hom (X : FTS S) : IsSeparated X.hom := X.prop.1.1

/-- The structure morphism of an object of `FTS S` is locally of finite type. -/
instance locallyOfFiniteType_hom (X : FTS S) : LocallyOfFiniteType X.hom := X.prop.1.2

/-- The structure morphism of an object of `FTS S` is quasi-compact. -/
instance quasiCompact_hom (X : FTS S) : QuasiCompact X.hom := X.prop.2

/-- A scheme separated and of finite type over `S`, as an object of `FTS S`. -/
@[sga "4 Vbis 5.3.1"]
abbrev mk {X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] : FTS S :=
  MorphismProperty.Over.mk ⊤ f ⟨⟨‹_›, ‹_›⟩, ‹_›⟩

end FTS

end AlgebraicGeometry
