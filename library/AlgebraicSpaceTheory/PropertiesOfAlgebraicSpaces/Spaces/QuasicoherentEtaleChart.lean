/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentEtaleChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence

/-!
# Coverings of the final object by étale charts

The restriction of a module on the small étale site of an algebraic space `X` to étale charts
detects whether it is quasi-coherent.  This file proves the geometric part: a surjective étale chart
covers the final object of the small étale site, and so do the affine étale charts.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.coversTop_of_isSurjective`: a surjective étale chart covers
  the final object.
* `AlgebraicGeometry.Space.SmallEtale.coversTop_affineCharts`: the affine étale charts cover the
  final object.

## References

* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- An étale chart of an algebraic space which is surjective on points covers the final object of
the small étale site. -/
theorem SmallEtale.coversTop_of_isSurjective (hF : IsAlgebraicSpace B S hS F)
    (U : SmallEtale B S hS F) (hsurj : IsSurjective B S hS U.1.hom) :
    (SmallEtale.topology B S hS F).CoversTop (fun _ : PUnit.{u + 2} ↦ U) := by
  have hsurjP := (presheafSurjective_iff_isSurjective_yoneda B S hS F hF
    U.1.left U.1.hom).2 hsurj
  intro W
  refine smallEtale_sieve_of_pointwise_covering B S hS F W _ fun z ↦ ?_
  let g := W.1.hom
  let hrep : yoneda.relativelyRepresentable U.1.hom := U.property.rep
  have hetale : Etale ((BigFppfOver.toScheme B S hS).map (hrep.snd g)) :=
    U.property.property g (hrep.fst g) (hrep.snd g) (hrep.isPullback g)
  have hqSurj : Surjective ((BigFppfOver.toScheme B S hS).map (hrep.snd g)) :=
    hsurjP.property g (hrep.fst g) (hrep.snd g) (hrep.isPullback g)
  have hw : yoneda.map (hrep.fst' g) ≫ U.1.hom = yoneda.map (hrep.snd g) ≫ g := by
    rw [Functor.relativelyRepresentable.map_fst']
    exact hrep.w g
  let V : SmallEtale B S hS F := ⟨CostructuredArrow.mk (yoneda.map (hrep.snd g) ≫ g),
    etale_comp_of_scheme B S hS (hrep.snd g) g hetale W.property⟩
  obtain ⟨y, hy⟩ := hqSurj.surj z
  exact ⟨V, ObjectProperty.homMk (CostructuredArrow.homMk (hrep.snd g) rfl),
    ⟨PUnit.unit, ⟨ObjectProperty.homMk (CostructuredArrow.homMk (hrep.fst' g) hw)⟩⟩, y, hy⟩

/-- The affine étale charts of a presheaf cover the final object of the small étale site. -/
theorem SmallEtale.coversTop_affineCharts :
    (SmallEtale.topology B S hS F).CoversTop
      (fun U : {U : SmallEtale B S hS F //
          IsAffine ((BigFppfOver.toScheme B S hS).obj
            ((SmallEtale.toOver B S hS F).obj U))} ↦ U.1) := by
  intro W
  refine smallEtale_sieve_of_pointwise_covering B S hS F W _ fun z ↦ ?_
  obtain ⟨O, hO, hz, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top z)
  exact ⟨openChart B S hS F W O, openChartInclusion B S hS F W O,
    ⟨⟨openChart B S hS F W O, hO⟩, ⟨𝟙 _⟩⟩,
    (range_toScheme_map_openChartInclusion B S hS F W O).ge hz⟩

end Space

end AlgebraicGeometry

end
