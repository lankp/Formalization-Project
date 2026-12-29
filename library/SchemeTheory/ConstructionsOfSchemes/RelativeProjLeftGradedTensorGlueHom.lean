/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjLeftGradedTensorGlueHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.TensorSheaf
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjLeftGradedTensorGlueChart
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQuasicoherent
public import SchemeTheory.ConstructionsOfSchemes.Stalk

/-!
# Property (6) of Tag 01O7: the canonical map out of the tensor product

Let `s` be a relative `Proj` situation and let `ℳ`, `𝒩` be left graded modules over its graded
algebra with quasi-coherent homogeneous pieces. Property (6) of Tag 01O7 asserts a canonical map

`ℳ̃ ⊗_𝒪 𝒩̃ ⟶ (ℳ ⊗_𝒜 𝒩)~`

on the relative projective spectrum — the relative form of the map of Tag 01MK. This file
constructs it, by glueing the chart members
`DCAG.RelativeProj.Situation.moduleSheafTensorChartMap` along the chart cover.

The glueing is `DCAG.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover`, whose
compatibility hypothesis asks that two chart members act equally on the sections over any open of
the relative projective spectrum seen by both charts. That hypothesis is reached in three steps:

* an arbitrary pair of charts is reduced to a nested pair by
  `DCAG.RelativeProj.Situation.localApp_relativeProjChart_eq_of_nested`;
* for a nested pair, an arbitrary section is reduced to the images of pure tensors by
  `DCAG.AlgebraicGeometry.ModuleHomGlue.localApp_eq_of_toTensorSheafSection`;
* on the image of a pure tensor the two members are computed, through the identifications of the
  glued sheaves with their chart sheaves, and the resulting identity is the fibre square
  `DCAG.RelativeProj.Situation.modulePushforwardMap_moduleChartTensorMap`.

The map is **not** an isomorphism, and nothing here says it is:
`DCAG.EvenWeightProj.not_isIso_associatedModuleSheafTensorMap` exhibits a graded ring and two
graded modules over it for which the absolute map of Tag 01MK is not invertible.

## Main results

* `DCAG.RelativeProj.Situation.moduleSheafChartIso_hom_map_eqToHom` and
  `...chartSectionsIso_map_eqToHom_moduleSheafChartIso_inv`: the two transports between an open
  lying in a chart and the image of its preimage cancel against the chart identification, so
  reading a section of a glued sheaf through the chart identification is reading it through the
  glueing datum.

## Implementation notes

The transition of the glueing datum of `ℳ̃` is
`DCAG.RelativeProj.Situation.modulePushforwardMap`
(`DCAG.RelativeProj.Situation.modulePushforwardMap_chartSectionsIso`), so the nested identity,
read through the glueing datum on the smaller chart, is exactly the fibre square of
`library/SchemeTheory/ConstructionsOfSchemes/RelativeProjLeftGradedTensorGlue.lean`. No comparison
of the
pushed-forward *tensor* chart sheaves is needed, and none is constructed: the square is only ever
read on the image of a pure tensor, and there the two factors transport separately by their own
`modulePushforwardMap`.

Heartbeats are counted cumulatively over a declaration and cannot be raised in this library, so
every step whose cost is a single large definitional unfolding is a declaration of its own. Two
such crossings occur here: the identification of
`DCAG.RingedSpace.tensorSheafUnit` with
`DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection`, which is made on bare
variables in `DCAG.RelativeProj.Situation.toTensorSheafSection_map`, and the decomposition of
the chart member into its defining composite, which is made in
`library/SchemeTheory/ConstructionsOfSchemes/RelativeProjLeftGradedTensorGlueChart.lean`. Making
either
inside a
statement about a relative projective spectrum exceeds the budget.

`AlgebraicGeometry.ProjectiveSpectrum.isPrime` is installed as a local instance at file scope, as
in the other files of this chain: an `attribute [local instance]` inside a namespace does not
survive the `end`.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01MK](https://stacks.math.columbia.edu/tag/01MK)
* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)

## Not done here

Properties (1) to (5), (7) and (8) of Tag 01O7 are elsewhere. The map constructed here is not
compared with the relative tensor product of Tag 01MK in any other presentation, and no
hypothesis under which it becomes an isomorphism is given.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.GradedLocalization DCAG.ProjModuleComparison
open DCAG.AlgebraicGeometry.ProjSheafFunctoriality
open scoped TensorProduct

universe u

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

namespace DCAG.RelativeProj.Situation

open DCAG.SheafOfModules DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.AlgebraicGeometry.ModuleHomGlue

attribute [local instance] sectionModuleDecomposition

/-- Restriction along two morphisms of opens in opposite directions is the identity: the two
opens are then equal and the composite is the identity morphism. -/
private theorem map_map_eq_self {X : Scheme.{u}} (M : X.Modules) {U U' : X.Opens}
    (g₁ : (op U : (TopologicalSpace.Opens X)ᵒᵖ) ⟶ op U')
    (g₂ : (op U' : (TopologicalSpace.Opens X)ᵒᵖ) ⟶ op U)
    (w : ToType (M.val.obj (op U))) :
    (M.val.presheaf.map g₂) ((M.val.presheaf.map g₁) w) = w := by
  obtain rfl : U = U' := le_antisymm (leOfHom g₂.unop) (leOfHom g₁.unop)
  obtain rfl : g₁ = 𝟙 _ := Subsingleton.elim _ _
  obtain rfl : g₂ = 𝟙 _ := Subsingleton.elim _ _
  simp
  rfl

/-- An isomorphism of sheaves of modules on a scheme cancels its inverse on sections. -/
private theorem iso_hom_inv_app {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (Z : (TopologicalSpace.Opens X)ᵒᵖ) (y : ToType (N.val.obj Z)) :
    (e.hom.val.app Z).hom ((e.inv.val.app Z).hom y) = y :=
  congrArg (fun k : N ⟶ N => (k.val.app Z).hom y) e.inv_hom_id

variable {s : Situation.{u}} (ℳ 𝒩 : SheafOfModules.LeftGradedModule.{u, u, u} s.algebra)
  [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] [∀ n : ℤ, (𝒩.piece n).IsQuasicoherent]

/-- Reading a section of `ℳ̃` written through the chart identification backwards on the chart it
came from returns it, up to the identification of the preimage of the image of an open with the
open. -/
public theorem chartSectionsIso_moduleSheafChartIso_inv
    (𝒬 : SheafOfModules.LeftGradedModule.{u, u, u} s.algebra)
    [∀ n : ℤ, (𝒬.piece n).IsQuasicoherent] (W : s.base.affineOpens)
    (U₁ : (AlgebraicGeometry.Proj (s.sectionRingGrading W.1)).Opens)
    (z : ToType ((moduleChart 𝒬 W).val.obj (op U₁))) :
    ((modulesDirectedGlueData 𝒬).chartSectionsIso W
          ((relativeProjChart s W).image_le_opensRange U₁)).hom
        (((moduleSheafChartIso 𝒬 W).inv.val.app (op U₁)).hom z)
      = ((moduleChart 𝒬 W).val.presheaf.map
          (eqToHom ((relativeProjChart s W).preimage_image_eq U₁)).op) z := by
  have hz := (iso_hom_inv_app (moduleSheafChartIso 𝒬 W) (op U₁) z).symm.trans
    ((modulesDirectedGlueData 𝒬).toModulesGlueData.chartIso_hom_app W U₁
      (((moduleSheafChartIso 𝒬 W).inv.val.app (op U₁)).hom z))
  exact ((congrArg (fun w => ((moduleChart 𝒬 W).val.presheaf.map
        (eqToHom ((relativeProjChart s W).preimage_image_eq U₁)).op) w) hz).trans
    (map_map_eq_self (moduleChart 𝒬 W) _ _ _)).symm

/-- **Reading a section of `𝒬̃` over an open lying in a chart on that chart**: the chart
identification, applied to the section transported onto the image of the preimage, is the reading
given by the glueing datum. The two transports along the identification of an open inside a chart
with the image of its preimage cancel. -/
public theorem moduleSheafChartIso_hom_map_eqToHom
    (𝒬 : SheafOfModules.LeftGradedModule.{u, u, u} s.algebra)
    [∀ n : ℤ, (𝒬.piece n).IsQuasicoherent] (W : s.base.affineOpens)
    {V₀ : (relativeProj s).Opens} (hV : V₀ ≤ (relativeProjChart s W).opensRange)
    (p : relativeProjChart s W ''ᵁ (relativeProjChart s W ⁻¹ᵁ V₀) = V₀)
    (a : ToType ((moduleSheaf 𝒬).val.obj (op V₀))) :
    (((moduleSheafChartIso 𝒬 W).hom.val.app (op (relativeProjChart s W ⁻¹ᵁ V₀))).hom
        (((moduleSheaf 𝒬).val.presheaf.map (eqToHom p).op) a))
      = ((modulesDirectedGlueData 𝒬).chartSectionsIso W hV).hom a := by
  refine Eq.trans ((modulesDirectedGlueData 𝒬).toModulesGlueData.chartIso_hom_app W
    (relativeProjChart s W ⁻¹ᵁ V₀) _) ?_
  refine Eq.trans (congrArg _
    ((modulesDirectedGlueData 𝒬).toModulesGlueData.chartSectionsIso_restrict
      W hV (le_of_eq p) a)) ?_
  exact map_map_eq_self (moduleChart 𝒬 W) _ _ _

/-- **Writing a section of the chart sheaf back as a section of `𝒬̃` over an open lying in the
chart**: the inverse chart identification, transported onto the open, is undone by the reading of
the glueing datum. -/
public theorem chartSectionsIso_map_eqToHom_moduleSheafChartIso_inv
    (𝒬 : SheafOfModules.LeftGradedModule.{u, u, u} s.algebra)
    [∀ n : ℤ, (𝒬.piece n).IsQuasicoherent] (W : s.base.affineOpens)
    {V₀ : (relativeProj s).Opens} (hV : V₀ ≤ (relativeProjChart s W).opensRange)
    (p : relativeProjChart s W ''ᵁ (relativeProjChart s W ⁻¹ᵁ V₀) = V₀)
    (z : ToType ((moduleChart 𝒬 W).val.obj (op (relativeProjChart s W ⁻¹ᵁ V₀)))) :
    ((modulesDirectedGlueData 𝒬).chartSectionsIso W hV).hom
        (((moduleSheaf 𝒬).val.presheaf.map (eqToHom p.symm).op)
          (((moduleSheafChartIso 𝒬 W).inv.val.app
            (op (relativeProjChart s W ⁻¹ᵁ V₀))).hom z))
      = z := by
  refine Eq.trans ((modulesDirectedGlueData 𝒬).toModulesGlueData.chartSectionsIso_restrict
    W ((relativeProjChart s W).image_le_opensRange _) (le_of_eq p.symm) _) ?_
  refine Eq.trans (congrArg _ (chartSectionsIso_moduleSheafChartIso_inv 𝒬 W _ z)) ?_
  exact map_map_eq_self (moduleChart 𝒬 W) _ _ _

end DCAG.RelativeProj.Situation

end
