/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/DenseFlatLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.GenericFlatness

/-!
# Generic flatness of a morphism of finite type

## Main results

* `AlgebraicGeometry.exists_dense_open_flat_finitePresentation_structureSheaf`: a morphism of finite
  type to a reduced scheme is flat and of finite presentation over a dense open.

## References

* [Stacks Project, Tag 052B](https://stacks.math.columbia.edu/tag/052B)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A morphism of finite type to a reduced scheme is flat and of finite presentation over a dense
open of the target. -/
theorem exists_dense_open_flat_finitePresentation_structureSheaf
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsReduced Y]
    [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ U : Y.Opens,
      Dense (U : Set Y) ∧
        Flat (f.resLE U (f ⁻¹ᵁ U) le_rfl) ∧
        FinitePresentation (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
  let F : X.Modules := SheafOfModules.unit.{u} X.ringCatSheaf
  have : F.IsQuasicoherent := DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
  have : F.IsFiniteType := structureSheaf_isFiniteType X
  obtain ⟨U, hU, hflat, hfp, -, -⟩ := exists_dense_open_flat_finitePresentation f F
  exact ⟨U, hU, hflat, hfp⟩

/-- Let `f : X ⟶ Y` be of finite type with `Y` reduced, and let `Z` be a closed subset of `X`, with
the reduced structure.  Then `X` and `Z` are each flat and of finite presentation over a dense open
of `Y`. -/
theorem exists_dense_opens_flat_source_and_closed {X Y : Scheme.{u}} (f : X ⟶ Y) [IsReduced Y]
    [LocallyOfFiniteType f] [QuasiCompact f] (Z : Set X) (hZ : IsClosed Z) :
    ∃ U V : Y.Opens, Dense (U : Set Y) ∧ Dense (V : Set Y) ∧
      Flat (f.resLE U (f ⁻¹ᵁ U) le_rfl) ∧
      FinitePresentation (f.resLE U (f ⁻¹ᵁ U) le_rfl) ∧
      Flat (((Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩).subschemeι ≫ f).resLE
        V (((Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩).subschemeι ≫ f) ⁻¹ᵁ V) le_rfl) ∧
      FinitePresentation (((Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩).subschemeι ≫ f).resLE
        V (((Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩).subschemeι ≫ f) ⁻¹ᵁ V) le_rfl) := by
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩
  let g : I.subscheme ⟶ Y := I.subschemeι ≫ f
  have : LocallyOfFiniteType g := inferInstance
  have : QuasiCompact g := inferInstance
  obtain ⟨U, hU, hflat, hfp⟩ := exists_dense_open_flat_finitePresentation_structureSheaf f
  obtain ⟨V, hV, hflatZ, hfpZ⟩ := exists_dense_open_flat_finitePresentation_structureSheaf g
  exact ⟨U, V, hU, hV, hflat, hfp, hflatZ, hfpZ⟩

end AlgebraicGeometry
