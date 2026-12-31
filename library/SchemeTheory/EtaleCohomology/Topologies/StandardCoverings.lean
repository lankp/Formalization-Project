/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/StandardCoverings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs

/-!
# Coverings for the five standard topologies

A covering of a scheme `T` for the fppf, syntomic, smooth, étale or Zariski topology is a jointly
surjective family of morphisms to `T` with the property of the topology; these families form
Mathlib's `AlgebraicGeometry.Scheme.precoverage`. A standard covering of an affine scheme is a
finite one by affine schemes whose members have a standard form.

## Main definitions

* `AlgebraicGeometry.CoveringTopology`: the five topologies.
* `AlgebraicGeometry.coveringMorphismProperty`: the property of the members of a covering.
* `AlgebraicGeometry.IsStandardCovering`: standard coverings of an affine scheme.

## References

* [Stacks Project, Tag 03X8](https://stacks.math.columbia.edu/tag/03X8)
* [Stacks Project, Tag 03X9](https://stacks.math.columbia.edu/tag/03X9)
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- The fppf, syntomic, smooth, étale and Zariski topologies. -/
inductive CoveringTopology where
  | fppf | syntomic | smooth | etale | zariski
  deriving DecidableEq

/-- The property that the members of a covering have, for each of the five topologies. -/
@[stacks 03X8 "morphism property for each topology"]
abbrev coveringMorphismProperty (τ : CoveringTopology) :
    MorphismProperty Scheme.{u} :=
  match τ with
  | .fppf => @Flat ⊓ @LocallyOfFinitePresentation
  | .syntomic => @Syntomic
  | .smooth => @Smooth
  | .etale => @Etale
  | .zariski => @IsOpenImmersion

add_to_stacks 03X8 "precoverage of jointly surjective families"
  AlgebraicGeometry.Scheme.precoverage
add_to_stacks 03X8 "joint surjectivity and componentwise property"
  AlgebraicGeometry.Scheme.ofArrows_mem_precoverage_iff

/-- A family `f i : U i ⟶ T` of morphisms of affine schemes is a standard covering if it is finite
and jointly surjective and its members have the standard form of the topology. -/
@[stacks 03X9]
structure IsStandardCovering (τ : CoveringTopology) {T : Scheme.{u}} [IsAffine T]
    {I : Type v} (U : I → Scheme.{u}) (f : ∀ i, U i ⟶ T) : Prop where
  /-- The family has finitely many members. -/
  finite_index : Finite I
  /-- Every source is affine. -/
  affine_source : ∀ i, IsAffine (U i)
  /-- The images of the members cover the target. -/
  jointly_surjective : (⋃ i, Set.range (f i)) = Set.univ
  /-- Every member has the standard affine form attached to the topology. -/
  standard : ∀ i,
    match τ with
    | .fppf => Flat (f i) ∧ FinitePresentation (f i)
    | .syntomic => @IsStandardSyntomic (U i) T (affine_source i) inferInstance (f i)
    | .smooth => @IsStandardSmooth (U i) T (affine_source i) inferInstance (f i)
    | .etale => Etale (f i)
    | .zariski => ∃ a : Γ(T, ⊤), ∃ e : U i ≅ (T.basicOpen a).toScheme,
        f i = e.hom ≫ (T.basicOpen a).ι

end AlgebraicGeometry
