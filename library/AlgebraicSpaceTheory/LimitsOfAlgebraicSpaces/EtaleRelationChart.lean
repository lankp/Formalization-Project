/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/EtaleRelationChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasMorphismDescent

/-!
# The kernel pair of an étale chart

## Main results

* `AlgebraicGeometry.Space.exists_etale_kernelPair`: the kernel pair of an étale chart is a scheme
  with étale projections.

## References

* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The kernel pair of an étale chart is a scheme, and its projections are étale. -/
theorem exists_etale_kernelPair {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {W : BigFppfOver B S hS} (p : yoneda.obj W ⟶ X)
    (hp : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p) :
    ∃ (T : BigFppfOver B S hS) (t s : T ⟶ W),
      IsPullback (yoneda.map t) (yoneda.map s) p p ∧
      Etale ((BigFppfOver.toScheme B S hS).map t) ∧
      Etale ((BigFppfOver.toScheme B S hS).map s) := by
  obtain ⟨T, t, s, hpb⟩ := exists_kernelPair_of_etale_atlas B S hS p hp
  exact ⟨T, t, s, hpb, hp.property p (yoneda.map s) t hpb.flip,
    hp.property p (yoneda.map t) s hpb⟩

end AlgebraicGeometry.Space
