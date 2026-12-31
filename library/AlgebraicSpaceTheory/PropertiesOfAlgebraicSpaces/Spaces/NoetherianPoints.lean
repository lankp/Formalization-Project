/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import Preliminaries.Topology.Noetherian.Image
public import Preliminaries.Topology.Noetherian.QuasiCompactLocally
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian

/-!
# The topology of a locally Noetherian algebraic space

The space of points of a locally Noetherian algebraic space is locally Noetherian. It is Noetherian
if the algebraic space is also quasi-compact (Stacks 04ZF).

## Main results

* `AlgebraicGeometry.Space.isLocallyNoetherianSpace_of_isLocallyNoetherian`
* `AlgebraicGeometry.Space.noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian`

## References

* [Stacks Project, Tag 04ZF](https://stacks.math.columbia.edu/tag/04ZF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

include hF

/-- The space of points of a locally Noetherian algebraic space is a locally Noetherian topological
space (Stacks 04ZF, part (1)). -/
@[stacks 04ZF "part (1)"]
theorem isLocallyNoetherianSpace_of_isLocallyNoetherian
    (hN : HasEtaleLocalProperty B S hS F (fun X : Scheme.{u} ↦ IsLocallyNoetherian X)) :
    IsLocallyNoetherianSpace (points B S hS F) := by
  obtain ⟨U, f, hsurj, hetale, hloc⟩ := hN
  have hUloc : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) := hloc
  have hU : IsLocallyNoetherianSpace (points B S hS (yoneda.obj U)) :=
    (_root_.AlgebraicGeometry.isLocallyNoetherianSpace_of_isLocallyNoetherian
      ((BigFppfOver.toScheme B S hS).obj U)).of_homeomorph
      (schemePointsHomeomorph B S hS U).symm
  exact hU.of_isOpenMap_surjective _ (continuous_pointsMap B S hS f)
    (AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS f hetale)
    ((presheafSurjective_iff_isSurjective_yoneda B S hS F hF U f).mp hsurj)

/-- The space of points of a quasi-compact locally Noetherian algebraic space is a Noetherian
topological space (Stacks 04ZF, part (2)). -/
@[stacks 04ZF "part (2)"]
theorem noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian
    (hqc : IsQuasiCompactSpace B S hS F)
    (hN : HasEtaleLocalProperty B S hS F (fun X : Scheme.{u} ↦ IsLocallyNoetherian X)) :
    NoetherianSpace (points B S hS F) :=
  have : CompactSpace (points B S hS F) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS F hF).mp hqc
  noetherianSpace_of_isLocallyNoetherianSpace _
    (isLocallyNoetherianSpace_of_isLocallyNoetherian B S hS F hF hN)

end AlgebraicGeometry.Space
