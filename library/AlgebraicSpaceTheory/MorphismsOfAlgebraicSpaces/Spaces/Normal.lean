/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Normal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.PropertiesOfSchemes.Regular
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty

/-!
# Normal algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsNormal`: an algebraic space with a normal étale atlas.

## Main results

* `AlgebraicGeometry.Space.isNormal_iff_forall_etale`: an algebraic space is normal if and only if
  every scheme étale over it is normal.

## References

* [Stacks Project, Tag 03E6](https://stacks.math.columbia.edu/tag/03E6)
* [Stacks Project, Tag 03E8](https://stacks.math.columbia.edu/tag/03E8)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An algebraic space is normal if it has a surjective étale chart by a normal scheme. -/
abbrev IsNormal (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  HasEtaleLocalProperty B S hS F (fun X : Scheme.{u} ↦ _root_.AlgebraicGeometry.IsNormal X)

/-- An algebraic space is normal if and only if every scheme étale over it is normal. -/
theorem isNormal_iff_forall_etale (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) :
    IsNormal B S hS F ↔
      ∀ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ F),
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf g →
        _root_.AlgebraicGeometry.IsNormal ((BigFppfOver.toScheme B S hS).obj V) :=
  exists_atlas_iff_forall_etale B S hS F
    (fun X : Scheme.{u} ↦ _root_.AlgebraicGeometry.IsNormal X) hF

end AlgebraicGeometry.Space

end
