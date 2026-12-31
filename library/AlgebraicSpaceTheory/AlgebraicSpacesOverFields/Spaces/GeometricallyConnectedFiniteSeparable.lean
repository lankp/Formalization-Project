/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricallyConnectedFiniteSeparable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnected
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.PointsRelocalized
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocallyCompactPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Preliminaries.CommutativeAlgebra.GeometricallyConnected
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Varieties.Geometrically.ConnectedAffine
public import SchemeTheory.Varieties.Geometrically.IrreducibleGaloisAction
public import SchemeTheory.Varieties.Geometrically.QuasiCompactOpen

/-!
# Quasi-compact open subspaces and field-valued points

## Main results

* `AlgebraicGeometry.Space.FieldValuedPoint.mem_obj_iff_class_mem_range`: a field-valued point lies
  in an open subspace if and only if its class does
* `AlgebraicGeometry.Space.exists_isQuasiCompactSpace_isOpenSubspace_range_subset`: the
  quasi-compact open subspaces give a basis of the topology of `|F|`

## References

* [Stacks Project, Tag 0A17](https://stacks.math.columbia.edu/tag/0A17)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### Field-valued points of an open subspace -/

section OpenSubspace

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A field-valued point of an algebraic space `F` lies in an open subspace `V` if and only if its
class in `|F|` lies in the image of `|V|`. -/
theorem FieldValuedPoint.mem_obj_iff_class_mem_range
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F) (V : Subfunctor F)
    (hV : IsOpenSubspace B S hS V) (p : FieldValuedPoint B S hS F) :
    p.value ∈ V.obj (op p.siteObject) ↔
      p.class B S hS F ∈ Set.range (pointsMap B S hS V.toFunctor V.ι) := by
  refine ⟨fun hp ↦ ⟨(⟨p.carrier, p.contained, p.toBase, ⟨p.value, hp⟩⟩ :
    FieldValuedPoint B S hS V.toFunctor).class B S hS V.toFunctor, rfl⟩, fun hp ↦ ?_⟩
  obtain ⟨f, hf⟩ := (factorsThrough_openSubspace_iff_points B S hS hF
    (isAlgebraicSpace_yoneda B S hS p.siteObject) V hV (yonedaEquiv.symm p.value)).2 (by
      rintro _ ⟨z, rfl⟩
      rwa [FieldValuedPoint.pointsMap_eq_class])
  have hval := congrArg yonedaEquiv hf
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at hval
  exact hval ▸ (yonedaEquiv f).property

/-- Every point of an open subset `U` of `|F|` lies in the image of `|V|` for a quasi-compact open
subspace `V` whose image is contained in `U`. -/
theorem exists_isQuasiCompactSpace_isOpenSubspace_range_subset
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (U : Set (points B S hS F)) (hU : IsOpen U) (x : points B S hS F) (hx : x ∈ U) :
    ∃ V : Subfunctor F, IsOpenSubspace B S hS V ∧ IsQuasiCompactSpace B S hS V.toFunctor ∧
      x ∈ Set.range (pointsMap B S hS V.toFunctor V.ι) ∧
      Set.range (pointsMap B S hS V.toFunctor V.ι) ⊆ U := by
  obtain ⟨W, ⟨hWopen, hWcompact, hxW⟩, hWU⟩ :=
    (hasBasis_nhds_isOpen_isCompact B S hS F hF x).mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨V, hV, hVrange⟩ := exists_isOpenSubspace_range_pointsMap_eq B S hS hF W hWopen
  refine ⟨V, hV, ?_, by rwa [hVrange], by rwa [hVrange]⟩
  refine (isQuasiCompactSpace_iff_compactSpace_points B S hS V.toFunctor hV.1).2 ⟨?_⟩
  refine (isEmbedding_pointsMap_of_isImmersion B S hS hF V.ι
    (isImmersion_of_isOpenImmersion B S hS hV.2)).isCompact_iff.mpr ?_
  rwa [Set.image_univ, hVrange]

end OpenSubspace

end AlgebraicGeometry.Space
