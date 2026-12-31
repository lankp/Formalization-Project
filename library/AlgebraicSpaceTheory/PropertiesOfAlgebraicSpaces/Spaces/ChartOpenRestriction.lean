/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartOpenRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Morphisms of étale charts restricted to opens

Let $g : V → U$ be a morphism of étale charts of a presheaf $F$ on the big fppf site of $S$. For an
open $O$ of $U$, the restriction $g^{-1}(O) → O$ is again a morphism of étale charts of $F$.

## Main definitions

* `AlgebraicGeometry.Space.chartSchemeMap`: the morphism of schemes underlying a morphism of étale
  charts.
* `AlgebraicGeometry.Space.openSubHomOfRestrict`: the restriction $σ^{-1}(O) → O$ of a morphism of
  the big fppf site over $S$.
* `AlgebraicGeometry.Space.openChartRestrict`: the restriction $g^{-1}(O) → O$ as a morphism of
  étale charts.

## Main results

* `AlgebraicGeometry.Space.openSubHomOfRestrict_comp_openSubHom`,
  `AlgebraicGeometry.Space.openChartRestrict_comp_openChartInclusion`: the restrictions are
  compatible with the inclusions of the opens.

## References

* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

variable {B S hS F} in
/-- The morphism of schemes underlying a morphism of étale charts of `F`. -/
abbrev chartSchemeMap {U V : SmallEtale B S hS F} (g : V ⟶ U) :
    chartScheme V ⟶ chartScheme U :=
  (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map g)

variable {B S hS F} in
/-- A morphism of étale charts of `F` commutes with the maps to `F`. -/
theorem yoneda_map_toOver_map_comp_hom {U V : SmallEtale B S hS F} (g : V ⟶ U) :
    yoneda.map ((SmallEtale.toOver B S hS F).map g) ≫ U.obj.hom = V.obj.hom :=
  ((SmallEtale.inclusion B S hS F).map g).w

/-! ### Restriction of a morphism of the site to an open and its preimage -/

variable {B S hS F} in
/-- The restriction $σ^{-1}(O) → O$ of a morphism `σ`, in the category `Sch_κ` of the site. -/
noncomputable def openSubSchemeHomOfRestrict {A A' : BigFppfOver B S hS} (σ : A' ⟶ A)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    (openSub A' ((BigFppfOver.toScheme B S hS).map σ ⁻¹ᵁ O)).left ⟶ (openSub A O).left :=
  ObjectProperty.homMk ((BigFppfOver.toScheme B S hS).map σ ∣_ O)

variable {B S hS F} in
/-- The morphism of schemes underlying `AlgebraicGeometry.Space.openSubSchemeHomOfRestrict` is the
restricted morphism. -/
theorem inclusion_map_openSubSchemeHomOfRestrict {A A' : BigFppfOver B S hS} (σ : A' ⟶ A)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    B.inclusion.map (openSubSchemeHomOfRestrict σ O) =
      (BigFppfOver.toScheme B S hS).map σ ∣_ O :=
  rfl

variable {B S hS F} in
/-- The restriction $σ^{-1}(O) → O$ followed by the inclusion of $O$ is the inclusion of $σ^{-1}(O)$
followed by `σ`. -/
theorem openSubSchemeHomOfRestrict_comp_left {A A' : BigFppfOver B S hS} (σ : A' ⟶ A)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    openSubSchemeHomOfRestrict σ O ≫ (openSubHom A O).left =
      (openSubHom A' ((BigFppfOver.toScheme B S hS).map σ ⁻¹ᵁ O)).left ≫ σ.left := by
  apply B.inclusion.map_injective
  rw [B.inclusion.map_comp, B.inclusion.map_comp,
    inclusion_map_openSubSchemeHomOfRestrict]
  change _ ≫ (BigFppfOver.toScheme B S hS).map (openSubHom A O) =
    (BigFppfOver.toScheme B S hS).map
        (openSubHom A' ((BigFppfOver.toScheme B S hS).map σ ⁻¹ᵁ O)) ≫
      (BigFppfOver.toScheme B S hS).map σ
  rw [toScheme_map_openSubHom, toScheme_map_openSubHom]
  exact morphismRestrict_ι _ O

variable {B S hS F} in
/-- The restriction $σ^{-1}(O) → O$ of a morphism `σ` of the big fppf site over $S$. -/
noncomputable def openSubHomOfRestrict {A A' : BigFppfOver B S hS} (σ : A' ⟶ A)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    openSub A' ((BigFppfOver.toScheme B S hS).map σ ⁻¹ᵁ O) ⟶ openSub A O :=
  Over.homMk (openSubSchemeHomOfRestrict σ O) (by
    change openSubSchemeHomOfRestrict σ O ≫ (openSubHom A O).left ≫ A.hom =
      (openSubHom A' ((BigFppfOver.toScheme B S hS).map σ ⁻¹ᵁ O)).left ≫ A'.hom
    rw [← Category.assoc, openSubSchemeHomOfRestrict_comp_left, Category.assoc,
      Over.w σ])

variable {B S hS F} in
/-- The restriction $σ^{-1}(O) → O$ followed by the inclusion of $O$ is the inclusion of $σ^{-1}(O)$
followed by `σ`, over $S$. -/
theorem openSubHomOfRestrict_comp_openSubHom {A A' : BigFppfOver B S hS} (σ : A' ⟶ A)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    openSubHomOfRestrict σ O ≫ openSubHom A O =
      openSubHom A' ((BigFppfOver.toScheme B S hS).map σ ⁻¹ᵁ O) ≫ σ :=
  Over.OverMorphism.ext (openSubSchemeHomOfRestrict_comp_left σ O)

/-! ### Restriction of a morphism of étale charts to an open and its preimage -/

/-- The morphism of étale charts $g^{-1}(O) → O$ given by a morphism of étale charts $g : V → U$ and
an open $O$ of $U$. -/
noncomputable def openChartRestrict {U V : SmallEtale B S hS F} (g : V ⟶ U)
    (O : (chartScheme U).Opens) :
    openChart B S hS F V (chartSchemeMap g ⁻¹ᵁ O) ⟶ openChart B S hS F U O :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (openSubHomOfRestrict ((SmallEtale.toOver B S hS F).map g) O) (by
      change yoneda.map (openSubHomOfRestrict ((SmallEtale.toOver B S hS F).map g) O) ≫
          yoneda.map (openSubHom ((SmallEtale.toOver B S hS F).obj U) O) ≫ U.obj.hom =
          yoneda.map (openSubHom ((SmallEtale.toOver B S hS F).obj V)
            (chartSchemeMap g ⁻¹ᵁ O)) ≫ V.obj.hom
      rw [← yoneda_map_toOver_map_comp_hom g, ← Category.assoc, ← Category.assoc,
        ← yoneda.map_comp, ← yoneda.map_comp,
        openSubHomOfRestrict_comp_openSubHom ((SmallEtale.toOver B S hS F).map g) O]))

/-- The restriction $g^{-1}(O) → O$ followed by the inclusion of $O$ in $U$ is the inclusion of
$g^{-1}(O)$ in $V$ followed by $g$. -/
theorem openChartRestrict_comp_openChartInclusion {U V : SmallEtale B S hS F} (g : V ⟶ U)
    (O : (chartScheme U).Opens) :
    openChartRestrict B S hS F g O ≫ openChartInclusion B S hS F U O =
      openChartInclusion B S hS F V (chartSchemeMap g ⁻¹ᵁ O) ≫ g :=
  ObjectProperty.hom_ext _ <| CostructuredArrow.hom_ext _ _ <|
    openSubHomOfRestrict_comp_openSubHom ((SmallEtale.toOver B S hS F).map g) O

end AlgebraicGeometry.Space

end
