/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CokernelAffineSurjectivityFromCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelAffineSurjectivity
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite

/-!
# Images and cokernels of modules which are cartesian on affine charts

Let $f \colon M \to N$ be a morphism of modules on an algebraic space which are cartesian on affine
étale charts. Its image and its cokernel are cartesian on affine charts, and the maps to them are
surjective on the sections over affine charts.

## Main results

* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_image_of_cartesian`: the image is cartesian.
* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_cokernel_of_cartesian`: the cokernel is
  cartesian.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_cokernel_of_cartesian`: the cokernel is
  quasi-coherent.

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- For a morphism of modules cartesian on affine charts, the map onto its image is surjective on
the sections over an affine étale chart. -/
theorem surjective_val_app_factorThruImage_of_cartesian
    {M N : Modules.{u, u} B S hS F hF} (f : M ⟶ N)
    (hM : IsCartesianOnAffineCharts M) (hN : IsCartesianOnAffineCharts N)
    (U : SmallEtale B S hS F)
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U)) :
    Function.Surjective ((Abelian.factorThruImage f).val.app (op U)) :=
  surjective_val_app_of_epi_of_cartesian (Abelian.factorThruImage f) hM
    (isCartesianOnAffineCharts_kernel_factorThruImage f hM hN) U hU

/-- The image of a morphism of modules cartesian on affine charts is cartesian on affine charts. -/
theorem isCartesianOnAffineCharts_image_of_cartesian
    {M N : Modules.{u, u} B S hS F hF} (f : M ⟶ N)
    (hM : IsCartesianOnAffineCharts M) (hN : IsCartesianOnAffineCharts N) :
    IsCartesianOnAffineCharts (Abelian.image f) := by
  have hk : IsCartesianOnAffineCharts (kernel f) := isCartesianOnAffineCharts_kernel f hM hN
  have hki : IsCartesianOnAffineCharts (kernel (cokernel.π (kernel.ι f))) :=
    IsCartesianOnAffineCharts.of_iso (asIso (Abelian.factorThruImage (kernel.ι f))) hk
  have hiso : ∀ W : SmallEtale B S hS F, Function.Surjective
      ((Abelian.factorThruImage (kernel.ι f)).val.app (op W)) := fun W ↦
    (bijective_moduleHom_app (Abelian.factorThruImage (kernel.ι f))
      (inv (Abelian.factorThruImage (kernel.ι f))) (IsIso.hom_inv_id _)
      (IsIso.inv_hom_id _) W).2
  exact IsCartesianOnAffineCharts.of_iso (Abelian.coimageIsoImage f)
    (isCartesianOnAffineCharts_cokernel (kernel.ι f) (cokernel.π (kernel.ι f))
      (fun W hW ↦ surjective_val_app_of_epi_of_cartesian (cokernel.π (kernel.ι f)) hM hki W hW)
      (fun W _ ↦ SheafOfModules.exact_val_app_cokernel_π (kernel.ι f) (op W) (hiso W))
      hk hM)

/-- For a morphism of modules cartesian on affine charts, the map onto its cokernel is surjective on
the sections over an affine étale chart. -/
theorem surjective_val_app_cokernel_π_of_cartesian
    {M N : Modules.{u, u} B S hS F hF} (f : M ⟶ N)
    (hM : IsCartesianOnAffineCharts M) (hN : IsCartesianOnAffineCharts N)
    (U : SmallEtale B S hS F)
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U)) :
    Function.Surjective ((cokernel.π f).val.app (op U)) :=
  surjective_val_app_of_epi_of_cartesian (cokernel.π f) hN
    (isCartesianOnAffineCharts_image_of_cartesian f hM hN) U hU

/-- The cokernel of a morphism of modules cartesian on affine charts is cartesian on affine charts.
-/
theorem isCartesianOnAffineCharts_cokernel_of_cartesian
    {M N : Modules.{u, u} B S hS F hF} (f : M ⟶ N)
    (hM : IsCartesianOnAffineCharts M) (hN : IsCartesianOnAffineCharts N) :
    IsCartesianOnAffineCharts (cokernel f) :=
  isCartesianOnAffineCharts_cokernel f (cokernel.π f)
    (fun U hU ↦ surjective_val_app_cokernel_π_of_cartesian f hM hN U hU)
    (fun U hU ↦ SheafOfModules.exact_val_app_cokernel_π f (op U)
      (surjective_val_app_factorThruImage_of_cartesian f hM hN U hU))
    hM hN

/-- The cokernel of a morphism of modules cartesian on affine charts is quasi-coherent. -/
theorem isQuasicoherentOnSite_cokernel_of_cartesian
    {M N : Modules.{u, u} B S hS F hF} (f : M ⟶ N)
    (hM : IsCartesianOnAffineCharts M) (hN : IsCartesianOnAffineCharts N) :
    (cokernel f).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isCartesianOnAffineCharts _
    (isCartesianOnAffineCharts_cokernel_of_cartesian f hM hN)

end AlgebraicGeometry.Space
