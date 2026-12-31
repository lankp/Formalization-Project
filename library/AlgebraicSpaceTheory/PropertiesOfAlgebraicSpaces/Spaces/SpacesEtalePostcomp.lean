/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtalePostcomp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePostcomp

/-!
# Composition with an étale morphism on the spaces-étale sites

An étale morphism `f : X ⟶ Y` of algebraic spaces over `S` gives a functor from the spaces-étale
site of `X` to that of `Y`, which sends `W ⟶ X` to its composite with `f`.

## Main definitions

* `AlgebraicGeometry.Space.spacesEtalePostcomp`: this functor.

## Main results

* `AlgebraicGeometry.Space.isContinuous_spacesEtalePostcomp`: it is continuous.

## References

* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03FT](https://stacks.math.columbia.edu/tag/03FT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The functor between the spaces-étale sites given by composition with an étale morphism `f`. -/
noncomputable def spacesEtalePostcomp (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    SpacesEtale B S hS X ⥤ SpacesEtale B S hS Y :=
  (IsEtaleOver B S hS Y).lift (SpacesEtale.inclusion B S hS X ⋙ Over.map f)
    (fun W ↦ isEtale_comp B S hS W.property hf)

/-- Composition with an étale morphism preserves fibre products. -/
instance preservesPullbacks_spacesEtalePostcomp (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    PreservesLimitsOfShape WalkingCospan (spacesEtalePostcomp B S hS f hf) :=
  have : ReflectsLimitsOfShape WalkingCospan (SpacesEtale.toSpaces B S hS Y) := inferInstance
  have : PreservesLimitsOfShape WalkingCospan
      (spacesEtalePostcomp B S hS f hf ⋙ SpacesEtale.toSpaces B S hS Y) := by
    change PreservesLimitsOfShape WalkingCospan (SpacesEtale.toSpaces B S hS X)
    infer_instance
  preservesLimitsOfShape_of_reflects_of_preserves _ (SpacesEtale.toSpaces B S hS Y)

/-- Composition with an étale morphism maps coverings to coverings. -/
theorem precoverage_le_comap_spacesEtalePostcomp (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    SpacesEtale.precoverage B S hS X ≤
      (SpacesEtale.topology B S hS Y).toPrecoverage.comap
        (spacesEtalePostcomp B S hS f hf) := by
  intro W R hR
  obtain ⟨E, rfl, hE⟩ := hR
  rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
    ← PreZeroHypercover.presieve₀_map]
  exact Precoverage.generate_mem_toGrothendieck
    ⟨E.map (spacesEtalePostcomp B S hS f hf), rfl, hE⟩

/-- Composition with an étale morphism is continuous for the spaces-étale topologies. -/
instance isContinuous_spacesEtalePostcomp (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    (spacesEtalePostcomp B S hS f hf).IsContinuous
      (SpacesEtale.topology B S hS X) (SpacesEtale.topology B S hS Y) :=
  DCAG.Sites.isContinuous_toGrothendieck_of_le_comap _ _ _
    (precoverage_le_comap_spacesEtalePostcomp B S hS f hf)

end AlgebraicGeometry.Space

end
