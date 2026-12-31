/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartOpensOfOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleEtaleChartTransport

/-!
# Open immersions into an étale chart

An open immersion $V \to U$ into an étale chart $U$ of an algebraic space $X$ makes $V$ an étale
chart of $X$, isomorphic to the chart of the image of $V$.

## Main definitions

* `AlgebraicGeometry.Space.etaleChartIsoChartOpensOfIsOpenImmersion`: the isomorphism of the two
  charts.

## Main results

* `AlgebraicGeometry.Space.isEtale_yoneda_map_comp_of_isOpenImmersion`: $V \to X$ is étale.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For an étale chart $U \to X$ and an open immersion $V \to U$, the composite $V \to X$ is étale.
-/
theorem isEtale_yoneda_map_comp_of_isOpenImmersion {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (U : SmallEtale B S hS X) {V : BigFppfOver B S hS} (u : V ⟶ U.obj.left)
    [AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map u)] :
    IsEtale B S hS (yoneda.map u ≫ U.obj.hom) := by
  rw [isEtale_iff_presheaf_of_yoneda]
  exact etale_comp_of_scheme B S hS u U.obj.hom inferInstance U.property

/-- For an étale chart $U$ of $X$ and an open immersion $u \colon V \to U$, the chart $V$ of $X$ is
isomorphic to the open $u(V)$ of $U$ as a chart. -/
def etaleChartIsoChartOpensOfIsOpenImmersion {X : AlgebraicSpaces B S hS}
    (U : SmallEtale B S hS X.1) {V : BigFppfOver B S hS} (u : V ⟶ U.obj.left)
    [AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map u)] :
    etaleChartOfIsEtale B S hS (yoneda.map u ≫ U.obj.hom)
        (isEtale_yoneda_map_comp_of_isOpenImmersion B S hS U u) ≅
      (chartOpens B S hS U).obj ((BigFppfOver.toScheme B S hS).map u).opensRange :=
  let f := (BigFppfOver.toScheme B S hS).map u
  let e : V ≅ chartOpenOver B S hS U f.opensRange :=
    Over.isoMk (ObjectProperty.isoMk _ f.isoOpensRange) (by
      apply ObjectProperty.hom_ext
      change f.isoOpensRange.hom ≫ f.opensRange.ι ≫ U.obj.left.hom.hom = V.hom.hom
      rw [Scheme.Hom.isoOpensRange_hom_ι_assoc]
      exact congrArg (fun g ↦ g.hom) (Over.w u))
  have he : e.hom ≫ chartOpenOverι B S hS U f.opensRange = u := by
    apply Over.OverMorphism.ext
    apply ObjectProperty.hom_ext
    exact Scheme.Hom.isoOpensRange_hom_ι f
  ObjectProperty.isoMk _ (CostructuredArrow.isoMk e (by
    change yoneda.map e.hom ≫ yoneda.map (chartOpenOverι B S hS U f.opensRange) ≫ U.obj.hom =
      yoneda.map u ≫ U.obj.hom
    rw [← Category.assoc, ← Functor.map_comp, he]))

end AlgebraicGeometry.Space
