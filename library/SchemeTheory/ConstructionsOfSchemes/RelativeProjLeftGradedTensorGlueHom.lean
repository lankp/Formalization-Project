/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjLeftGradedTensorGlueHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.TensorSheaf
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjLeftGradedTensorGlueChart
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQuasicoherent
public import SchemeTheory.ConstructionsOfSchemes.Stalk

/-!
# The identification of the sheaf of a graded module on a chart

Let `ℳ` be a graded module with quasi-coherent pieces over the graded algebra of a relative `Proj`,
and `ℳ̃` its sheaf. On the chart over an affine open `W` of the base there are two forms of the
identification of `ℳ̃` with the sheaf of the graded module `Γ(W, ℳ)`: as an isomorphism of sheaves
on the chart and as isomorphisms of the sections over the opens contained in the chart. They agree.

## Main results

* `DCAG.RelativeProj.Situation.moduleSheafChartIso_hom_map_eqToHom`: the two forms agree.
* `DCAG.RelativeProj.Situation.chartSectionsIso_map_eqToHom_moduleSheafChartIso_inv`: the inverse of
  the first is a right inverse of the second.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01MK](https://stacks.math.columbia.edu/tag/01MK)
* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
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

/-- For opens `U = U'` the restrictions of sections from `U` to `U'` and back are inverse to each
other. -/
private theorem map_map_eq_self {X : Scheme.{u}} (M : X.Modules) {U U' : X.Opens}
    (g₁ : (op U : (TopologicalSpace.Opens X)ᵒᵖ) ⟶ op U')
    (g₂ : (op U' : (TopologicalSpace.Opens X)ᵒᵖ) ⟶ op U)
    (w : ToType (M.val.obj (op U))) :
    (M.val.presheaf.map g₂) ((M.val.presheaf.map g₁) w) = w := by
  obtain rfl : U = U' := le_antisymm (leOfHom g₂.unop) (leOfHom g₁.unop)
  obtain rfl : g₁ = 𝟙 _ := Subsingleton.elim _ _
  obtain rfl : g₂ = 𝟙 _ := Subsingleton.elim _ _
  have h : M.val.presheaf.map (𝟙 (op U)) = 𝟙 _ := M.val.presheaf.map_id _
  exact congr($h _).trans congr($h w)

/-- An isomorphism of sheaves of modules sends the image of a section under its inverse to the
section. -/
private theorem iso_hom_inv_app {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (Z : (TopologicalSpace.Opens X)ᵒᵖ) (y : ToType (N.val.obj Z)) :
    (e.hom.val.app Z).hom ((e.inv.val.app Z).hom y) = y :=
  congrArg (fun k : N ⟶ N ↦ (k.val.app Z).hom y) e.inv_hom_id

variable {s : Situation.{u}} (ℳ 𝒩 : SheafOfModules.LeftGradedModule.{u, u, u} s.algebra)
  [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] [∀ n : ℤ, (𝒩.piece n).IsQuasicoherent]

/-- The section of `𝒬̃` over the image of `U₁` given by a section `z` of the sheaf on the chart
gives back `z`, up to the restriction for `U₁` and the inverse image of its image. -/
theorem chartSectionsIso_moduleSheafChartIso_inv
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
  exact ((congrArg (fun w ↦ ((moduleChart 𝒬 W).val.presheaf.map
        (eqToHom ((relativeProjChart s W).preimage_image_eq U₁)).op) w) hz).trans
    (map_map_eq_self (moduleChart 𝒬 W) _ _ _)).symm

/-- On an open contained in the chart over `W`, the isomorphism of sheaves and the isomorphism of
sections send a section of `𝒬̃` to the same section of the sheaf on the chart. -/
theorem moduleSheafChartIso_hom_map_eqToHom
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

/-- On an open contained in the chart over `W`, the section of `𝒬̃` given by a section `z` of the
sheaf on the chart gives back `z`. -/
theorem chartSectionsIso_map_eqToHom_moduleSheafChartIso_inv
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
