/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtalePostcomp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf

/-!
# Composition of étale charts with an étale morphism

An étale morphism `f : X ⟶ Y` of algebraic spaces over `S` gives a functor from the small étale site
of `X` to that of `Y`, which sends a chart `U ⟶ X` to its composite with `f`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtalePostcomp`: this functor.

## Main results

* `AlgebraicGeometry.Space.smallEtalePostcomp_isContinuous`: it is continuous.
* `AlgebraicGeometry.Space.smallEtalePostcomp_preservesPullbacks`: it preserves fibre products.

## References

* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The functor between the small étale sites given by composition with an étale morphism `f` of
algebraic spaces. -/
@[stacks 03LP "the postcomposition functor"]
def smallEtalePostcomp (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    SmallEtale B S hS X.1 ⥤ SmallEtale B S hS Y.1 :=
  (IsEtaleChart B S hS Y.1).lift
    (SmallEtale.inclusion B S hS X.1 ⋙ CostructuredArrow.map f.hom)
    (fun U ↦ hf _ U.1.hom U.2)

/-- The functor sends a chart `U ⟶ X` to its composite with `f`. -/
@[stacks 03LP "action on charts"]
theorem smallEtalePostcomp_obj_hom (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (U : SmallEtale B S hS X.1) :
    ((smallEtalePostcomp B S hS f hf).obj U).1.hom = U.1.hom ≫ f.hom := rfl

/-- Composition with an étale morphism preserves fibre products of étale charts. -/
instance smallEtalePostcomp_preservesPullbacks (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    PreservesLimitsOfShape WalkingCospan (smallEtalePostcomp B S hS f hf) :=
  have : ReflectsLimitsOfShape WalkingCospan (SmallEtale.toOver B S hS Y.1) := inferInstance
  have : PreservesLimitsOfShape WalkingCospan
      (smallEtalePostcomp B S hS f hf ⋙ SmallEtale.toOver B S hS Y.1) := by
    change PreservesLimitsOfShape WalkingCospan (SmallEtale.toOver B S hS X.1)
    infer_instance
  preservesLimitsOfShape_of_reflects_of_preserves _ (SmallEtale.toOver B S hS Y.1)

/-- Composition with an étale morphism maps coverings of étale charts of `X` to coverings of étale
charts of `Y`. -/
theorem precoverage_le_comap_smallEtalePostcomp (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    SmallEtale.precoverage B S hS X.1 ≤
      (SmallEtale.topology B S hS Y.1).toPrecoverage.comap
        (smallEtalePostcomp B S hS f hf) := by
  intro U R hR
  obtain ⟨E, rfl, hE⟩ := hR
  rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
    ← PreZeroHypercover.presieve₀_map]
  exact Precoverage.generate_mem_toGrothendieck ⟨E.map (smallEtalePostcomp B S hS f hf), rfl, hE⟩

/-- Composition with an étale morphism is continuous for the small étale topologies. -/
@[stacks 03LP "continuity"]
instance smallEtalePostcomp_isContinuous (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (smallEtalePostcomp B S hS f hf).IsContinuous
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Y.1) :=
  DCAG.Sites.isContinuous_toGrothendieck_of_le_comap _ _ _
    (precoverage_le_comap_smallEtalePostcomp B S hS f hf)

end AlgebraicGeometry.Space

end
