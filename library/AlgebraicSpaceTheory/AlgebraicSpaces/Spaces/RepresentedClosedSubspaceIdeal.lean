/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedClosedSubspaceIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartIdealSheafPreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingAffineSituation
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback

/-!
# The closed subspace of a closed subscheme

Let `j : R ⟶ V` be a closed immersion of schemes of the site.  The image of `h_R ⟶ h_V` is a
closed subspace of `h_V`, isomorphic to `h_R`.

## Main definitions

* `Space.closedSubspaceRange`: the closed subspace of `h_V`.
* `Space.rangeSpaceIso`: the isomorphism of `h_R` with it.

## Main results

* `Space.rangeSpaceIso_hom_comp_subspaceInclusion`: its composite with the inclusion is `h_j`.

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The closed subspace of `h_V` given by a closed immersion `R ⟶ V`. -/
noncomputable def closedSubspaceRange {R V : BigFppfOver B S hS} (j : R ⟶ V)
    (hj : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)) :
    ClosedSubspaces B S hS (yoneda.obj V) :=
  ⟨Subfunctor.range (yoneda.map j), isClosedSubspace_range_yoneda_map B S hS j hj⟩

/-- The algebraic space `closedSubspaceRange`. -/
noncomputable abbrev closedSubspaceRangeSpace {R V : BigFppfOver B S hS} (j : R ⟶ V)
    (hj : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)) :
    AlgebraicSpaces B S hS :=
  ⟨(closedSubspaceRange B S hS j hj).1.toFunctor,
    (closedSubspaceRange B S hS j hj).2.1⟩

/-- The isomorphism of `h_R` with its image in `h_V`. -/
noncomputable def rangeIsoPresheaf {R V : BigFppfOver B S hS} (j : R ⟶ V)
    (hj : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)) :
    yoneda.obj R ≅ (Subfunctor.range (yoneda.map j)).toFunctor :=
  haveI : Mono (yoneda.map j) := mono_yoneda_map_of_isClosedImmersion j hj
  asIso (Subfunctor.toRange (yoneda.map j))

/-- The morphism of `rangeIsoPresheaf` is the one onto the image. -/
@[simp]
theorem rangeIsoPresheaf_hom {R V : BigFppfOver B S hS} (j : R ⟶ V)
    (hj : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)) :
    (rangeIsoPresheaf B S hS j hj).hom = Subfunctor.toRange (yoneda.map j) :=
  rfl

/-- The isomorphism of the algebraic space `h_R` with its image in `h_V`. -/
noncomputable def rangeSpaceIso {R V : BigFppfOver B S hS} (j : R ⟶ V)
    (hj : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)) :
    (⟨yoneda.obj R, isAlgebraicSpace_yoneda B S hS R⟩ : AlgebraicSpaces B S hS) ≅
      closedSubspaceRangeSpace B S hS j hj where
  hom := ObjectProperty.homMk (rangeIsoPresheaf B S hS j hj).hom
  inv := ObjectProperty.homMk (rangeIsoPresheaf B S hS j hj).inv
  hom_inv_id := (ObjectProperty.ι (IsAlgebraicSpace B S hS)).map_injective
    (rangeIsoPresheaf B S hS j hj).hom_inv_id
  inv_hom_id := (ObjectProperty.ι (IsAlgebraicSpace B S hS)).map_injective
    (rangeIsoPresheaf B S hS j hj).inv_hom_id

/-- The morphism of `rangeSpaceIso` is the one onto the image. -/
@[simp]
theorem rangeSpaceIso_hom_hom {R V : BigFppfOver B S hS} (j : R ⟶ V)
    (hj : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)) :
    (rangeSpaceIso B S hS j hj).hom.hom = Subfunctor.toRange (yoneda.map j) :=
  rfl

/-- The composite of `rangeSpaceIso` with the inclusion in `h_V` is `h_j`. -/
theorem rangeSpaceIso_hom_comp_subspaceInclusion {R V : BigFppfOver B S hS} (j : R ⟶ V)
    (hj : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)) :
    (rangeSpaceIso B S hS j hj).hom ≫
        subspaceInclusion B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
          (closedSubspaceRange B S hS j hj) =
      representedSpaceMap B S hS j :=
  (ObjectProperty.ι (IsAlgebraicSpace B S hS)).map_injective (Subfunctor.toRange_ι (yoneda.map j))

end AlgebraicGeometry.Space
