/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SheafSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the part on open subschemes of
étale charts.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite

/-!
# Open subschemes of étale charts

An open subscheme of the scheme of an étale chart is again an étale chart.

## Main definitions

* `AlgebraicGeometry.Space.openSub`, `AlgebraicGeometry.Space.openSubHom`: an open subscheme of an
  object of the big fppf site over `S`, with its inclusion.
* `AlgebraicGeometry.Space.openChart`, `AlgebraicGeometry.Space.openChartInclusion`: an open
  subscheme of an étale chart, with its inclusion.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

variable {B S hS} in
/-- An open subscheme of an object of the big fppf site over `S`, as an object of that site. -/
noncomputable def openSub (A : BigFppfOver B S hS)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) : BigFppfOver B S hS :=
  Over.mk (B.inclusion.preimage
    (show B.inclusion.obj ⟨(O : Scheme),
        lt_of_le_of_lt (Scheme.size_coe_opens_le _ O) A.left.property⟩ ⟶
      B.inclusion.obj A.left from O.ι) ≫ A.hom)

variable {B S hS} in
/-- The inclusion of an open subscheme of an object of the big fppf site over `S`. -/
noncomputable def openSubHom (A : BigFppfOver B S hS)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) : openSub A O ⟶ A :=
  Over.homMk (B.inclusion.preimage
    (show B.inclusion.obj ⟨(O : Scheme),
        lt_of_le_of_lt (Scheme.size_coe_opens_le _ O) A.left.property⟩ ⟶
      B.inclusion.obj A.left from O.ι)) rfl

/-- The morphism of schemes of `openSubHom A O` is the inclusion of `O`. -/
theorem toScheme_map_openSubHom (A : BigFppfOver B S hS)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    (BigFppfOver.toScheme B S hS).map (openSubHom A O) = O.ι :=
  B.inclusion.map_preimage _

/-- The inclusion of an open subscheme of an object of the big fppf site over `S` is étale. -/
theorem etale_toScheme_map_openSubHom (A : BigFppfOver B S hS)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    Etale ((BigFppfOver.toScheme B S hS).map (openSubHom A O)) := by
  rw [toScheme_map_openSubHom]
  exact inferInstanceAs (Etale O.ι)

/-- An open subscheme of the scheme of an étale chart, as an étale chart. -/
noncomputable def openChart (U : SmallEtale B S hS X)
    (O : ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS X).obj U)).Opens) :
    SmallEtale B S hS X :=
  ⟨CostructuredArrow.mk (yoneda.map (openSubHom _ O) ≫ U.1.hom),
    etale_comp_of_scheme B S hS _ U.1.hom (etale_toScheme_map_openSubHom B S hS _ O)
      U.property⟩

/-- The inclusion of an open subscheme of an étale chart, as a morphism of étale charts. -/
noncomputable def openChartInclusion (U : SmallEtale B S hS X)
    (O : ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS X).obj U)).Opens) :
    openChart B S hS X U O ⟶ U :=
  ObjectProperty.homMk (CostructuredArrow.homMk (openSubHom _ O) rfl)

/-- The morphism of schemes of `openChartInclusion U O` is the inclusion of `O`. -/
theorem toScheme_map_toOver_map_openChartInclusion (U : SmallEtale B S hS X)
    (O : ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS X).obj U)).Opens) :
    (BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS X).map (openChartInclusion B S hS X U O)) = O.ι :=
  toScheme_map_openSubHom B S hS _ O

/-- The image of `openChartInclusion U O` in the scheme of `U` is `O`. -/
theorem range_toScheme_map_openChartInclusion (U : SmallEtale B S hS X)
    (O : ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS X).obj U)).Opens) :
    Set.range ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS X).map (openChartInclusion B S hS X U O))) = O := by
  rw [toScheme_map_toOver_map_openChartInclusion]
  exact O.range_ι

end AlgebraicGeometry.Space
