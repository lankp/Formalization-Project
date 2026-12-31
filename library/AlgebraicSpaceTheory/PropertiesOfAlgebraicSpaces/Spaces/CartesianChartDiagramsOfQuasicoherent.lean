/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CartesianChartDiagramsOfQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleCartesian

/-!
# The sections of a presented module over an affine chart

Let $M$ be a quasi-coherent module on an algebraic space with a global presentation. Over an affine
étale chart, the sections of $M$ are the cokernel of the sections of the presenting map.

## Main results

* `AlgebraicGeometry.Space.surjective_generators_app_of_isAffine`,
  `AlgebraicGeometry.Space.surjective_relations_app_of_isAffine`: the generators and the relations
  are surjective on sections.
* `AlgebraicGeometry.Space.exact_app_of_presentation`: the presentation is exact on sections.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The generators of a presentation of a quasi-coherent module are surjective on the sections over
an affine étale chart. -/
theorem surjective_generators_app_of_isAffine {M : Modules.{u, u} B S hS F hF}
    (hM : M.IsQuasicoherentOnSite) (P : M.Presentation) (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Function.Surjective (P.generators.π.val.app (op W)) :=
  surjective_val_app_of_epi_of_isCartesianOnAffineCharts P.generators.π inferInstance
    (isCartesianOnAffineCharts_free _)
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF M hM) W hW

/-- The relations of a presentation of a quasi-coherent module are surjective on the sections of the
kernel of the generators over an affine étale chart. -/
theorem surjective_relations_app_of_isAffine {M : Modules.{u, u} B S hS F hF}
    (hM : M.IsQuasicoherentOnSite) (P : M.Presentation) (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Function.Surjective (P.relations.π.val.app (op W)) :=
  surjective_val_app_of_epi_of_isCartesianOnAffineCharts P.relations.π inferInstance
    (isCartesianOnAffineCharts_free _)
    (isCartesianOnAffineCharts_kernel P.generators.π (isCartesianOnAffineCharts_free _)
      (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF M hM)) W hW

/-- A presentation of a quasi-coherent module is exact on the sections over an affine étale chart.
-/
theorem exact_app_of_presentation {M : Modules.{u, u} B S hS F hF}
    (hM : M.IsQuasicoherentOnSite) (P : M.Presentation) (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Function.Exact ((P.relations.π ≫ kernel.ι P.generators.π).val.app (op W))
      (P.generators.π.val.app (op W)) := by
  have h0 := SheafOfModules.exact_kernel_ι_val_app P.generators.π (op W)
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := (h0 y).mp hy
    obtain ⟨x, rfl⟩ := surjective_relations_app_of_isAffine B S hS F hF hM P W hW z
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact (h0 _).mpr ⟨_, rfl⟩

end AlgebraicGeometry.Space

end
