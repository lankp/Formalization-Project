/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartHomRestrSliceBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartAlphaBaseCase

/-!
# The components of a relocalization of a morphism on the slice at a chart

Let `X` be an algebraic space over a scheme `S` of a big fppf site `B`, let `ℐ ⊆ 𝒪_X` be a sheaf
of ideals which is cartesian on affine charts, let `U = X ∖ V(ℐ)`, let `𝒢` be coherent and `ℱ`
quasi-coherent and let `θ : 𝒢|_U ⟶ ℱ|_U`.  The one-chart gluing
`AlgebraicGeometry.Space.existsUnique_hom_of_single_chart_prod` and the relocalization statements
of `library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ChartPushBaseChange.lean` are
stated for *presheaves* of
modules over the structure presheaf, with the chart transport appearing as
`AlgebraicGeometry.Space.homRestr`; the chart transport
`AlgebraicGeometry.Space.chartAlphaSheaf` of `θ` and its component determination
`AlgebraicGeometry.Space.chartAlphaSheaf_val_app_eq_homOnChart_of_homRestrict` are stated for
morphisms of *sheaves* of modules on the slice of the small étale site at the chart.  **This file
joins the two spellings**, and draws the consequence the descent from the chart needs.

Both halves of the join are definitional.  `SheafOfModules.over` and the `restrFun` of
[Stacks, Tag 03EM] agree on underlying presheaves of modules, so the underlying morphism of a
morphism of the slice restrictions *is* a morphism of the `restrFun` restrictions with no
transport; and `AlgebraicGeometry.Space.homRestr` is evaluable with no base change, its component
over an object `Z` of the slice at the smaller chart being the component of the morphism itself
over the image of `Z` in the slice at the larger one.  What is new here is only that the two are
put side by side: nothing in the tree evaluates a relocalization of a morphism that was produced
as a morphism of sheaves of modules.

## Main results

* `DCAG.PresheafOfModules.homRestr_app_apply`: **the component of a relocalization, on a
  section**, by `rfl` — over an object `Z` of the slice at the smaller index it is the component
  of the morphism itself over `Over.mk (Z.hom ≫ f)`.  This is
  `DCAG.PresheafOfModules.toPresheaf_map_homRestr_app` read at the module component rather than
  at the underlying abelian presheaf, which is where a consumer with a section in hand needs it.

## Implementation notes

**The ext principle is stated generically and applied first-order.**  At the chart the ring over
which a component of a relocalization is linear is `(ORestr … A').obj Z`, and deciding that it is
the ring of the component of `α` over `Over.mk (Z.hom ≫ p)` costs the heartbeat budget if
`CategoryTheory.ModuleCat.hom_ext` is asked to infer it from a goal built out of chart data:
the chart-level ext times out at `whnf`, the generic one is instant and its
instantiation at the chart is first-order.  `homRestr_eq_of_forall_app_apply` therefore carries
the two indices and the morphism and nothing of the chart.

**The agreement is not over the kernel pair but over an open of it.**  Instantiating
`AlgebraicGeometry.Space.existsUnique_hom_of_single_chart_prod_openChart` with the complement of
the support as the covering family of `chartScheme (A ⨯ A)` is not possible:
`AlgebraicGeometry.Space.support_compl_idealSheafDataOfChart` is an *equality*, so that family
covers `chartScheme (A ⨯ A)` only when `ℐ = 𝒪_X`.  What is available, and what
`AlgebraicGeometry.Space.homRestr_openChartInclusion_homRestr_prod_eq` states, is the agreement
after relocalizing to the chart which the complement of the support cuts out — off the support
the component determination applies, and on the support nothing is known about the components of
the chart transport.  Raising the exponent of the ideal is what turns that into agreement over
the whole kernel pair, and it is not done here.

**No declaration here carries a `stacks` tag.**  This is an input to [Stacks, Tag 07UM], not an
assertion of it: the descent from the chart is not proved here, and the surjectivity clause of
Tag 07UM is therefore still unavailable.

## References

* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.PresheafOfModules

universe v₁ u₁ t₁

variable {C : Type u₁} [Category.{v₁} C] (O : Cᵒᵖ ⥤ CommRingCat)
  (M N : _root_.PresheafOfModules.{t₁} (ringPresheaf O))

/-- **The component of a relocalization, on a section.**  Over an object `Z` of the slice at the
smaller index the relocalization of `α` along `f` is `α` over `Over.mk (Z.hom ≫ f)`, the image of
`Z` in the slice at the larger index.

This holds by `rfl`: the restriction of a presheaf of modules to a slice has, over an object of
that slice, the sections of the module over its source, so no base change intervenes.  It is
`DCAG.PresheafOfModules.toPresheaf_map_homRestr_app` read at the module component. -/
theorem homRestr_app_apply {V U : C} (f : V ⟶ U)
    (α : (restrFun O U).obj M ⟶ (restrFun O U).obj N) (Z : (Over V)ᵒᵖ)
    (x : ((restrFun O V).obj M).obj Z) :
    ((homRestr O M N f α).app Z).hom x =
      ((α.app (op (Over.mk (Z.unop.hom ≫ f)))).hom x) := rfl

end DCAG.PresheafOfModules

end
