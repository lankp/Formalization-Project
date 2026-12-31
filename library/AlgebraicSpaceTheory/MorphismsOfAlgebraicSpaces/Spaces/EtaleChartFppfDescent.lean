/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartFppfDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation

/-!
# Étale charts of a morphism of schemes

## Main results

* `AlgebraicGeometry.Space.holdsOnEveryEtaleChart_yoneda_map_iff`: for a morphism of the site, a
  property étale local on the source and target holds on every étale chart exactly when it holds for
  the morphism of schemes.

## References

* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The identity of an object of the site is an étale chart of the presheaf it represents. -/
theorem presheaf_yoneda_map_id_etale (V : BigFppfOver B S hS) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map (𝟙 V)) := by
  refine (presheaf_yoneda_map_etale_iff B S hS (𝟙 V)).2 ?_
  rw [CategoryTheory.Functor.map_id]
  infer_instance

/-- Let `P` be a property of morphisms of schemes which is étale local on the source and target. It
holds on every étale chart of a morphism `k` of the site exactly when it holds for the morphism of
schemes underlying `k`. -/
theorem holdsOnEveryEtaleChart_yoneda_map_iff {P : MorphismProperty Scheme.{u}}
    (hP : IsEtaleLocalOnSourceAndTarget P) {V U : BigFppfOver B S hS} (k : V ⟶ U) :
    HoldsOnEveryEtaleChart B S hS P (yoneda.map k) ↔
      P ((BigFppfOver.toScheme B S hS).map k) := by
  refine ⟨fun h ↦ ?_, holdsOnEveryEtaleChart_yoneda_map B S hS hP k⟩
  exact h V U (yoneda.map (𝟙 V)) (yoneda.map (𝟙 U)) k
    (presheaf_yoneda_map_id_etale B S hS V) (presheaf_yoneda_map_id_etale B S hS U) (by simp)

end AlgebraicGeometry.Space

end
