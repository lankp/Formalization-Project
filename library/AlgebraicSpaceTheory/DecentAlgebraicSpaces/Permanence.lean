/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/Permanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Conditions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange

/-!
# Finiteness of chart and relation fibres along an étale morphism

## Main results

* `AlgebraicGeometry.Space.hasFiniteChartAndRelationFibersAt_of_isEtale`: for an étale morphism
  `f : X ⟶ Y` and a point `x` of `X`, if the affine étale charts of `Y` and their relations have
  finite fibres over `f(x)`, then those of `X` have finite fibres over `x`
* `AlgebraicGeometry.Space.hasFiniteChartAndRelationFibersAtEveryPoint_of_isEtale`: the same at all
  points

## References

* [Stacks Project, Tag 0ABU](https://stacks.math.columbia.edu/tag/0ABU)
* [Stacks Project, Tag 03JV](https://stacks.math.columbia.edu/tag/03JV)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f : X ⟶ Y` be étale. If the affine étale charts of `Y` and their relations have finite
fibres over `f(x)`, then the affine étale charts of `X` and their relations have finite fibres over
`x`. -/
theorem hasFiniteChartAndRelationFibersAt_of_isEtale (f : X ⟶ Y) (hf : IsEtale B S hS f)
    (x : points B S hS X)
    (hy : HasFiniteChartAndRelationFibersAt B S hS Y (pointsMap B S hS X f x)) :
    HasFiniteChartAndRelationFibersAt B S hS X x := by
  intro U hU φ hφ
  obtain ⟨hchart, hrel⟩ := hy U hU (φ ≫ f) (hf U φ hφ)
  refine ⟨hchart.subset fun z hz ↦ ?_, ?_⟩
  · simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
    rw [pointsMap_comp_apply, hz]
  let ρ : pullback φ φ ⟶ pullback (φ ≫ f) (φ ≫ f) :=
    pullback.lift (pullback.fst φ φ) (pullback.snd φ φ) (pullback.condition_assoc f)
  have hfst : ρ ≫ pullback.fst _ _ = pullback.fst φ φ := pullback.lift_fst _ _ _
  have hsnd : ρ ≫ pullback.snd _ _ = pullback.snd φ φ := pullback.lift_snd _ _ _
  have : Mono ρ := ⟨fun a b hab ↦ pullback.hom_ext
    (by simpa only [Category.assoc, hfst] using hab =≫ pullback.fst _ _)
    (by simpa only [Category.assoc, hsnd] using hab =≫ pullback.snd _ _)⟩
  refine (hrel.preimage (pointsMap_injective_of_mono B S hS ρ).injOn).subset fun z hz ↦ ?_
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
  rw [← pointsMap_comp_apply, reassoc_of% hfst, ← Category.assoc, pointsMap_comp_apply, hz]

/-- Let `f : X ⟶ Y` be étale. If the affine étale charts of `Y` and their relations have finite
fibres, then so have those of `X`. -/
theorem hasFiniteChartAndRelationFibersAtEveryPoint_of_isEtale (f : X ⟶ Y)
    (hf : IsEtale B S hS f)
    (hY : HasFiniteChartAndRelationFibersAtEveryPoint B S hS Y) :
    HasFiniteChartAndRelationFibersAtEveryPoint B S hS X :=
  fun x => hasFiniteChartAndRelationFibersAt_of_isEtale B S hS f hf x (hY _)

end AlgebraicGeometry.Space

end
