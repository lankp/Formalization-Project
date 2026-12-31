/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatDimensionStagePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Étale morphisms from schemes are étale charts

## Main results

* `AlgebraicGeometry.Space.isEtaleChart_of_isEtale`: an étale morphism from a scheme to an algebraic
  space is an étale chart.

## References

* [Stacks Project, Tag 03FR](https://stacks.math.columbia.edu/tag/03FR)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An étale morphism from a scheme to $F$ is an étale chart of $F$. -/
theorem isEtaleChart_of_isEtale {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {W : BigFppfOver B S hS} (p : yoneda.obj W ⟶ F) (hp : IsEtale B S hS p) :
    IsEtaleChart B S hS F (CostructuredArrow.mk p) := by
  have h := hp W (𝟙 (yoneda.obj W)) (presheaf_etale_id B S hS W)
  rwa [Category.id_comp] at h

end AlgebraicGeometry.Space
