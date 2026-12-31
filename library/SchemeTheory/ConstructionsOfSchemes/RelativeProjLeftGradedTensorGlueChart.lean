/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjLeftGradedTensorGlueChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjLeftGradedTensorGlue
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaRestrictionSections

/-!
# Sections of the sheaf of a graded module on nested charts

Let `ℳ` be a graded module with quasi-coherent pieces over the graded algebra of a relative `Proj`,
and `ℳ̃` its sheaf.

## Main results

* `DCAG.AlgebraicGeometry.ModuleHomGlue.localApp_apply`: the action of a morphism of the
  restrictions to an open immersion on the sections over an open of the image.
* `DCAG.RelativeProj.Situation.modulePushforwardMap_chartSectionsIso`: for `W ⊆ W'` the
  identifications of the sections of `ℳ̃` with those of the sheaves on the charts over `W` and `W'`
  are compatible with the comparison of these sheaves.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01MK](https://stacks.math.columbia.edu/tag/01MK)
* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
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

/-- The morphism `localApp f ψ hWV` on the sections over `V = f(W)` is the morphism `ψ` on the
sections over `W`, up to the restriction maps for `V = f(W)`. -/
theorem localApp_apply {W : X.Opens} {V : Y.Opens} (hWV : f ''ᵁ W = V)
    (x : ToType (M.val.obj (op V))) :
    localApp f ψ hWV x =
      N.presheaf.map (eqToHom hWV.symm).op
        (appImage f ψ W (M.presheaf.map (eqToHom hWV).op x)) := by
  subst hWV
  simp only [localApp, eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
  exact congrArg (appImage f ψ W) (id_eq x).symm

end DCAG.AlgebraicGeometry.ModuleHomGlue

namespace DCAG.RelativeProj.Situation

open DCAG.SheafOfModules

variable {s : Situation.{u}} (ℳ : SheafOfModules.LeftGradedModule.{u, u, u} s.algebra)
  [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent]

/-- Let `W ⊆ W'` be affine opens of the base and `x` a section of `ℳ̃` over an open of the chart
over `W`. The comparison of the sheaves on the two charts sends the section given by `x` on the
chart over `W'` to the one given by `x` on the chart over `W`. -/
theorem modulePushforwardMap_chartSectionsIso {W W' : s.base.affineOpens} (h : W ≤ W')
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
