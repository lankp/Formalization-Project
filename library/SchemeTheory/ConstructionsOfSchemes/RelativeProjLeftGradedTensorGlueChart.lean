/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjLeftGradedTensorGlueChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjLeftGradedTensorGlue
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaRestrictionSections

/-!
# The chart comparison of property (6) of Tag 01O7, transported onto the glued sheaves

Let `s` be a relative `Proj` situation and let `ℳ`, `𝒩` be left graded modules over its graded
algebra with quasi-coherent homogeneous pieces. Property (6) of Tag 01O7 asks for a morphism
`ℳ̃ ⊗_𝒪 𝒩̃ ⟶ (ℳ ⊗_𝒜 𝒩)~` on the relative projective spectrum, and
`DCAG.RelativeProj.Situation.moduleSheafTensorChartMap` is the member of that morphism over an
affine open `W` of the base: the chart comparison
`DCAG.RelativeProj.Situation.moduleChartTensorMap`, conjugated by the identification of the
restriction of a tensor product with the tensor product of the restrictions
(`DCAG.ProjectionFormula.restrictTensorIso` and
`DCAG.ProjectionFormula.tensorSheafIsoMk`) and by the chart identifications
`DCAG.RelativeProj.Situation.moduleSheafChartIso` of the two factors and of the target.

This file reads that conjugated morphism on a pure tensor of honest sections of `ℳ̃` and `𝒩̃`,
which is what the glueing of the chart members has to compare.

## Main results

* `DCAG.RelativeProj.Situation.modulePushforwardMap_chartSectionsIso`: **reading a section of
  `ℳ̃` on the chart over the larger of two nested affine opens of the base and then comparing the
  chart sheaves is reading it on the chart over the smaller one.** This identifies the transition
  of the glueing datum of `ℳ̃` with `DCAG.RelativeProj.Situation.modulePushforwardMap`.
* `DCAG.AlgebraicGeometry.ModuleHomGlue.localApp_apply`: the action of
  `DCAG.AlgebraicGeometry.ModuleHomGlue.localApp` on a section, as
  `DCAG.AlgebraicGeometry.ModuleHomGlue.appImage` conjugated by the restriction maps along the
  equality of opens that `localApp` transports along.

## Implementation notes

The two comparisons named `restrictTensorIso` — `DCAG.ProjectionFormula.restrictTensorIso`,
which the chart member is built from, and
`DCAG.AlgebraicGeometry.RestrictionSections.restrictTensorIso`, which has the description on
local sections — are the same term, and the second one's description applies to the first with no
bridge. The equality of the two *isomorphisms* is not provable within the heartbeat budget, but
the equality of their values on the image of a pure tensor is, and that is all that is used:
`DCAG.RelativeProj.Situation.restrictTensorIso_app_toTensorSheafSection_tmul` states it at the
`DCAG.ProjectionFormula` spelling and proves it by the `RestrictionSections` lemma.

Heartbeats are counted cumulatively over a declaration, and two steps here each cost most of a
budget on their own: the elaborator's decomposition of the four-term composite defining the chart
member, and the identification of the two spellings of the restriction comparison. Each is
therefore a declaration of its own — proved by `rfl` and by a single lemma application
respectively — and the main result composes them. Written as `have`s inside one proof the
declaration exceeds the budget, and the limit cannot be raised in this library.

`AlgebraicGeometry.ProjectiveSpectrum.isPrime` is installed as a local instance at file scope, as
in the files proving the fibre and glue identities: an `attribute [local instance]` inside a
namespace does not survive the `end`.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01MK](https://stacks.math.columbia.edu/tag/01MK)
* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)

## Not done here

No Stacks tag is carried. The morphism of property (6) of Tag 01O7 is not constructed: the
identity proved here is about one chart member on the image of a pure tensor, and the hypothesis
`hψ` of `DCAG.AlgebraicGeometry.ModuleHomGlue.existsUnique_hom_of_restrict_cover` compares two
chart members on an arbitrary section. Nothing here passes from pure tensors to arbitrary
sections.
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

namespace DCAG.AlgebraicGeometry.ModuleHomGlue

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {M N : Y.Modules}
  (ψ : M.restrict f ⟶ N.restrict f)

/-- `localApp` is `appImage` conjugated by the restriction maps along the equality of opens. -/
public theorem localApp_apply {W : X.Opens} {V : Y.Opens} (hWV : f ''ᵁ W = V)
    (x : ToType (M.val.obj (op V))) :
    localApp f ψ hWV x =
      N.presheaf.map (eqToHom hWV.symm).op
        (appImage f ψ W (M.presheaf.map (eqToHom hWV).op x)) := by
  subst hWV
  simp
  rfl

end DCAG.AlgebraicGeometry.ModuleHomGlue

namespace DCAG.RelativeProj.Situation

open DCAG.SheafOfModules

variable {s : Situation.{u}} (ℳ : SheafOfModules.LeftGradedModule.{u, u, u} s.algebra)
  [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent]

/-- Reading a section of `ℳ̃` on the chart over the bigger open and then comparing the chart
sheaves is reading it on the chart over the smaller open. -/
public theorem modulePushforwardMap_chartSectionsIso {W W' : s.base.affineOpens} (h : W ≤ W')
    {V : (relativeProj s).Opens} (hV : V ≤ (relativeProjChart s W).opensRange)
    (x : ToType ((moduleSheaf ℳ).val.obj (op V))) :
    ((modulePushforwardMap ℳ h).val.app (op V)).hom
        (((modulesDirectedGlueData ℳ).chartSectionsIso W'
          (hV.trans (opensRange_relativeProjChart_mono s h))).hom x)
      = ((modulesDirectedGlueData ℳ).chartSectionsIso W hV).hom x := by
  refine Eq.trans ?_ ((modulesDirectedGlueData ℳ).toModulesGlueData.trans_chartSectionsIso
    W' W (hV.trans (opensRange_relativeProjChart_mono s h)) hV x)
  refine Eq.trans ?_ ((modulesDirectedGlueData ℳ).pairTrans_eq_trans_symm h hV
    (((modulesDirectedGlueData ℳ).chartSectionsIso W'
      (hV.trans (opensRange_relativeProjChart_mono s h))).hom x)).symm
  exact (LinearEquiv.eq_symm_apply _).mpr
    ((LinearEquiv.ofBijective _ (bijective_modulePushforwardMap_app ℳ h hV)).symm_apply_apply _)

end DCAG.RelativeProj.Situation

end
