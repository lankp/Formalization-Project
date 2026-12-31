/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/LocallyCompactPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import Preliminaries.Topology.Compact.LocallyQuasiCompact

/-!
# Quasi-compact neighbourhoods in an algebraic space

## Main results

* `AlgebraicGeometry.Scheme.hasBasis_nhds_isOpen_isCompact`: the quasi-compact open neighbourhoods
  of a point of a scheme are a basis of its neighbourhoods.
* `AlgebraicGeometry.Space.hasBasis_nhds_isOpen_isCompact_points_yoneda`: the quasi-compact open
  neighbourhoods of a point of a representable presheaf are a basis of its neighbourhoods.
* `AlgebraicGeometry.Space.hasBasis_nhds_isOpen_isCompact`: the quasi-compact open neighbourhoods of
  a point of a scheme are a basis of its neighbourhoods.

## References

* [Stacks Project, Tag 04NN](https://stacks.math.columbia.edu/tag/04NN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The quasi-compact open neighbourhoods of a point of a scheme are a basis of its neighbourhoods.
-/
theorem Scheme.hasBasis_nhds_isOpen_isCompact {X : Scheme.{u}} (x : X) :
    (nhds x).HasBasis (fun U : Set X ↦ IsOpen U ∧ IsCompact U ∧ x ∈ U) id :=
  (nhds_basis_opens x).to_hasBasis (fun O ⟨hxO, hO⟩ ↦ by
      obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAO⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxO hO
      exact ⟨A, ⟨A.2, hA.isCompact, hxA⟩, hAO⟩)
    fun U ⟨hU, _, hxU⟩ ↦ ⟨U, ⟨hxU, hU⟩, subset_rfl⟩

namespace Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The quasi-compact open neighbourhoods of a point of a representable presheaf are a basis of its
neighbourhoods. -/
theorem hasBasis_nhds_isOpen_isCompact_points_yoneda (U : BigFppfOver B S hS)
    (x : points B S hS (yoneda.obj U)) :
    (nhds x).HasBasis
      (fun W : Set (points B S hS (yoneda.obj U)) ↦ IsOpen W ∧ IsCompact W ∧ x ∈ W) id :=
  (schemePointsHomeomorph B S hS U).symm.isOpenMap.hasBasis_nhds_isOpen_isCompact
    (schemePointsHomeomorph B S hS U).symm.continuous
    (schemePointsHomeomorph B S hS U).symm.surjective
    (fun z ↦ Scheme.hasBasis_nhds_isOpen_isCompact z) x

/-- The quasi-compact open neighbourhoods of a point of an algebraic space are a basis of its
neighbourhoods. -/
@[stacks 04NN "fundamental system of open quasi-compact neighbourhoods"]
theorem hasBasis_nhds_isOpen_isCompact (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) (x : points B S hS F) :
    (nhds x).HasBasis
      (fun W : Set (points B S hS F) ↦ IsOpen W ∧ IsCompact W ∧ x ∈ W) id := by
  obtain ⟨U, f, hsurj, hetale⟩ := hF.exists_atlas
  exact (AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS f
    hetale).hasBasis_nhds_isOpen_isCompact
    (continuous_pointsMap B S hS f)
    ((presheafSurjective_iff_isSurjective_yoneda B S hS F hF U f).mp hsurj)
    (hasBasis_nhds_isOpen_isCompact_points_yoneda B S hS U) x

end Space

end AlgebraicGeometry

end
