/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FieldFibreEmbedding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# The points of the fiber over a monomorphic field-valued point

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `Spec k ⟶ Y` a monomorphism that represents a
point `y`.  The map `|X_k| → |X|` on the points of the fiber is injective, and it is a homeomorphism
onto the fiber of `|f|` if it is inducing.

## Main results

* `AlgebraicGeometry.Space.injective_pointsMap_fst_fieldFibre`: the injectivity (Stacks 0AC8).
* `AlgebraicGeometry.Space.isEmbedding_pointsMap_fst_fieldFibre_of_isInducing`: the map is an
  embedding if it is inducing.

## References

* [Stacks Project, Tag 06RV](https://stacks.math.columbia.edu/tag/06RV)
* [Stacks Project, Tag 0AC8](https://stacks.math.columbia.edu/tag/0AC8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 0AC8**, injectivity.  If the field-valued point `p : Spec k ⟶ Y` is a monomorphism,
then `|X_k| → |X|` is injective. -/
@[stacks 0AC8 "injectivity on points"]
theorem injective_pointsMap_fst_fieldFibre (f : X ⟶ Y) (p : FieldValuedPoint B S hS Y)
    (hp : Mono (fieldMorphism B S hS Y p)) :
    Function.Injective (pointsMap B S hS (fieldFibre B S hS f p)
      (pullback.fst f (yonedaEquiv.symm p.value))) :=
  have := hp
  pointsMap_injective_of_mono B S hS _

/-- If the field-valued point `p : Spec k ⟶ Y` is a monomorphism and `|X_k| → |X|` is inducing, then
`|X_k| → |X|` is an embedding. -/
theorem isEmbedding_pointsMap_fst_fieldFibre_of_isInducing (f : X ⟶ Y)
    (p : FieldValuedPoint B S hS Y) (hp : Mono (fieldMorphism B S hS Y p))
    (hind : Topology.IsInducing (pointsMap B S hS (fieldFibre B S hS f p)
      (pullback.fst f (yonedaEquiv.symm p.value)))) :
    Topology.IsEmbedding (pointsMap B S hS (fieldFibre B S hS f p)
      (pullback.fst f (yonedaEquiv.symm p.value))) :=
  ⟨hind, injective_pointsMap_fst_fieldFibre B S hS f p hp⟩

end AlgebraicGeometry.Space

end
