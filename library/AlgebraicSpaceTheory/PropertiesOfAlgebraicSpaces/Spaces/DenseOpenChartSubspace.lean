/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DenseOpenChartSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Open subspaces cut out by a chart

Let `C` be an étale chart of `F` whose morphism `φ : U ⟶ F` is an open immersion.  The image of `φ`
is an open subspace of `F`, and a morphism from a scheme to `F` factors through `φ` if it does so on
points.  The points of the chart given by a Zariski open of `U` are computed.

## Main definitions

* `AlgebraicGeometry.Space.chartRange`: the image of a chart, as a subfunctor of `F`.

## Main results

* `AlgebraicGeometry.Space.exists_hom_of_range_pointsMap_subset`: factorization through a chart
  that is an open immersion.
* `AlgebraicGeometry.Space.range_pointsMap_openChart`: the points of the chart of a Zariski open.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The open subspace cut out by a chart -/

/-- The image of the morphism of an étale chart, as a subfunctor of `F`. -/
def chartRange (C : SmallEtale B S hS F) : Subfunctor F :=
  Subfunctor.range C.1.hom

/-- The image of a chart that is an open immersion is an open subspace. -/
theorem isOpenSubspace_chartRange (C : SmallEtale B S hS F)
    (hC : IsOpenImmersion B S hS C.1.hom) :
    IsOpenSubspace B S hS (chartRange C) :=
  isOpenSubspace_subfunctorRange B S hS (isAlgebraicSpace_yoneda B S hS _) hC

/-- The points of the image of a chart that is an open immersion are the image of the points of the
chart. -/
theorem range_pointsMap_ι_chartRange (C : SmallEtale B S hS F)
    (hC : IsOpenImmersion B S hS C.1.hom) :
    Set.range (pointsMap B S hS (chartRange C).toFunctor (chartRange C).ι) =
      Set.range (pointsMap B S hS (yoneda.obj C.obj.left) C.1.hom) :=
  have : Mono C.1.hom := mono_of_presheaf_isOpenImmersion hC
  range_pointsMap_ι_range B S hS C.1.hom

/-! ### Factoring a morphism through an open subspace -/

/-- A morphism from a scheme to `F` factors through an open subspace if it does so on points. -/
theorem exists_lift_of_range_pointsMap_subset {A : BigFppfOver B S hS} (q : yoneda.obj A ⟶ F)
    {W : Subfunctor F} (hW : IsOpenSubspace B S hS W)
    (h : Set.range (pointsMap B S hS (yoneda.obj A) q) ⊆
      Set.range (pointsMap B S hS W.toFunctor W.ι)) :
    ∃ τ : yoneda.obj A ⟶ W.toFunctor, τ ≫ W.ι = q :=
  have hle : openSubspaceOfPoints B S hS F (Set.range (pointsMap B S hS (yoneda.obj A) q)) ≤ W :=
    le_of_range_pointsMap_ι_subset B S hS hW
      (by rw [range_pointsMap_ι_openSubspaceOfPoints]; exact h)
  ⟨Subfunctor.lift q ((range_le_openSubspaceOfPoints_range_pointsMap q).trans hle),
    Subfunctor.lift_ι _ _⟩

/-- A morphism from a scheme to `F` factors through a chart that is an open immersion if it does so
on points. -/
theorem exists_hom_of_range_pointsMap_subset (C : SmallEtale B S hS F)
    (hC : IsOpenImmersion B S hS C.1.hom) {A : BigFppfOver B S hS} (k : yoneda.obj A ⟶ F)
    (h : Set.range (pointsMap B S hS (yoneda.obj A) k) ⊆
      Set.range (pointsMap B S hS (yoneda.obj C.obj.left) C.1.hom)) :
    ∃ σ : A ⟶ C.obj.left, yoneda.map σ ≫ C.1.hom = k := by
  obtain ⟨τ, hτ⟩ := exists_lift_of_range_pointsMap_subset k (isOpenSubspace_chartRange C hC)
    (by rw [range_pointsMap_ι_chartRange C hC]; exact h)
  have hmem : yonedaEquiv k ∈ Set.range (C.1.hom.app (op A)) := by
    rw [← hτ, yonedaEquiv_comp]
    exact (yonedaEquiv τ).2
  obtain ⟨σ, hσ⟩ := hmem
  refine ⟨σ, yonedaEquiv.injective ?_⟩
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  exact hσ

/-! ### Zariski opens of a chart -/

/-- The points of an open `O` of a scheme `A` are the points of `A` that lie in `O`. -/
theorem range_pointsMap_yoneda_map_openSubHom (A : BigFppfOver B S hS)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    Set.range (pointsMap B S hS (yoneda.obj (openSub A O)) (yoneda.map (openSubHom A O))) =
      pointsToScheme B S hS A ⁻¹' (O : Set ((BigFppfOver.toScheme B S hS).obj A)) := by
  have hrange : Set.range ((BigFppfOver.toScheme B S hS).map (openSubHom A O)) =
      (O : Set ((BigFppfOver.toScheme B S hS).obj A)) := by
    rw [toScheme_map_openSubHom]
    exact O.range_ι
  refine Set.eq_of_subset_of_subset ?_ fun w hw ↦ ?_
  · rintro y ⟨w, rfl⟩
    rw [Set.mem_preimage, pointsToScheme_pointsMap_yoneda, ← hrange]
    exact Set.mem_range_self _
  · refine exists_pointsMap_yonedaMap_eq_of_mem_range B S hS (openSubHom A O) w ?_
    rw [hrange]
    exact hw

/-- The points of the chart given by a Zariski open `O` of a chart `C` are the images of the points
of `C` that lie in `O`. -/
theorem range_pointsMap_openChart (C : SmallEtale B S hS F) (O : (chartScheme C).Opens) :
    Set.range (pointsMap B S hS (yoneda.obj (openChart B S hS F C O).obj.left)
        (openChart B S hS F C O).1.hom) =
      pointsMap B S hS (yoneda.obj C.obj.left) C.1.hom ''
        (pointsToScheme B S hS C.obj.left ⁻¹' (O : Set (chartScheme C))) := by
  change Set.range (pointsMap B S hS (yoneda.obj (openSub C.obj.left O))
    (yoneda.map (openSubHom C.obj.left O) ≫ C.1.hom)) = _
  rw [pointsMap_comp, Set.range_comp, range_pointsMap_yoneda_map_openSubHom]

end AlgebraicGeometry.Space
