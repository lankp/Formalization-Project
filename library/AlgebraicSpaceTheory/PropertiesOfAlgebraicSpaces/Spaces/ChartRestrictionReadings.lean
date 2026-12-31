/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartRestrictionReadings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite

/-!
# The two restrictions of a module to an étale chart

The restrictions `AlgebraicGeometry.Space.restrictToChart` and
`AlgebraicGeometry.Space.restrictToChartScheme` of an $𝒪_X$-module to an étale chart differ in the
way in which an open of the chart becomes an étale chart of $X$. This file compares the inclusions
of opens and the changes of scalars of the two.

## Main results

* `AlgebraicGeometry.Space.homMk_opens_ι_eq_preimage`: the two inclusions of an open agree.
* `AlgebraicGeometry.Space.chartRestrictionRingHom_eq`: the two changes of scalars agree.

## References

* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- The inclusion of an open of a scheme of the site, as a morphism of `Sch_κ`, is the preimage of
the inclusion under the fully faithful functor from `Sch_κ` to schemes. -/
theorem homMk_opens_ι_eq_preimage (A : BigFppfOver B S hS)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    (ObjectProperty.homMk O.ι :
        (⟨(O : Scheme), lt_of_le_of_lt (Scheme.size_coe_opens_le _ O) A.left.property⟩ :
          B.Schemes) ⟶ A.left) =
      B.inclusion.preimage
        (show B.inclusion.obj
            ⟨(O : Scheme), lt_of_le_of_lt (Scheme.size_coe_opens_le _ O) A.left.property⟩ ⟶
          B.inclusion.obj A.left from O.ι) :=
  B.inclusion.map_injective (B.inclusion.map_preimage _).symm

/-- The changes of scalars of `AlgebraicGeometry.Space.restrictToChart` and
`AlgebraicGeometry.Space.restrictToChartScheme` are equal. -/
theorem chartRestrictionRingHom_eq (U : SmallEtale B S hS X) :
    chartRestrictionRingHom B S hS hX U = chartSchemeRestrictionRingHom B S hS X U :=
  rfl

end AlgebraicGeometry.Space

end
