/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeAmple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafification
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne

/-!
# The identity chart of an algebraic space represented by a scheme

## Main definitions

* `AlgebraicGeometry.Space.idEtaleChart`: a scheme over the base as the identity étale chart of the
  algebraic space it represents.

## References

* [Stacks Project, Tag 0D31](https://stacks.math.columbia.edu/tag/0D31)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The identity of the algebraic space represented by a scheme `U` over the base, as an étale
chart. -/
def idEtaleChart (U : BigFppfOver B S hS) : SmallEtale B S hS (yoneda.obj U) :=
  ⟨CostructuredArrow.mk (𝟙 (yoneda.obj U)), by
    apply presheaf_id_of_iso B S hS
    intro V W f hf
    have : IsIso f := hf
    change Etale ((BigFppfOver.toScheme B S hS).map f)
    infer_instance⟩

end AlgebraicGeometry.Space

end
