/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationMono/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Topology.LocallyConstant.Algebra
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.Topology.Dimension.DimensionFunctionDifference
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.Topology.Sober
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import Preliminaries.Topology.Noetherian.QuasiCompactLocally
public import SchemeTheory.ConstructionsOfSchemes.Nagata

/-!
# Sections of a reduced scheme inject into its normalization

Let `f : X ⟶ Y` be a dominant morphism, quasi-compact and quasi-separated.  The normalization of
`Y` in `X` is dominant over `Y`, and if `Y` is reduced, then its structure map on sections is
injective over every open subset.

## Main results

* `DCAG.AlgebraicGeometry.Normalization.isDominant_fromNormalization`
* `DCAG.AlgebraicGeometry.Normalization.injective_fromNormalization_app`

## References

* [Stacks Project, Tag 0C1R](https://stacks.math.columbia.edu/tag/0C1R)
* [Stacks Project, Tag 035N](https://stacks.math.columbia.edu/tag/035N)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.Normalization

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]

/-- If `f : X ⟶ Y` is dominant, then so is the normalization of `Y` in `X` over `Y`. -/
theorem isDominant_fromNormalization [IsDominant f] :
    IsDominant f.fromNormalization := by
  have : IsDominant (f.toNormalization ≫ f.fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]
    infer_instance
  exact IsDominant.of_comp f.toNormalization f.fromNormalization

/-- If `f : X ⟶ Y` is dominant and `Y` is reduced, then the sections of `Y` over an open subset
inject into those of the normalization of `Y` in `X`. -/
theorem injective_fromNormalization_app [IsReduced Y] [IsDominant f] (U : Y.Opens) :
    Function.Injective (f.fromNormalization.app U) := by
  have : IsDominant f.fromNormalization := isDominant_fromNormalization f
  have : IsSchemeTheoreticallyDominant f.fromNormalization :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  exact Scheme.Hom.app_injective _ U

end DCAG.AlgebraicGeometry.Normalization
