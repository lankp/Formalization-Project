/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealSheafSections/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.Locality
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Sections of a kernel of sheaves of modules and of an ideal sheaf

The sections over an object of the kernel of a morphism `g` of sheaves of modules are the kernel of
`g` on sections, since evaluation at an object preserves limits.

## Main results

* `DCAG.ModuleKernelSections.exists_section_of_app_eq_zero`: a section killed by `g` comes from a
  section of `kernel g`.
* `DCAG.ClosedImmersion.exists_idealSheaf_section`: a section of the structure sheaf killed by the
  comorphism of a morphism of schemes comes from a section of its ideal sheaf. It is unique by
  `DCAG.Conormal.Locality.idealSheaf_section_injective`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe v v₁ u₁ u

namespace DCAG.ModuleKernelSections

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- Evaluation of sheaves of modules at an object of the site preserves zero morphisms. -/
instance evaluation_preservesZeroMorphisms (X : Cᵒᵖ) :
    (SheafOfModules.evaluation.{v} R X).PreservesZeroMorphisms :=
  ⟨fun _ _ ↦ rfl⟩

/-- A section of `N` over `X` that `g : N ⟶ P` maps to zero is the image of a section of `kernel g`
over `X`. -/
theorem exists_section_of_app_eq_zero {N P : _root_.SheafOfModules.{v} R} (g : N ⟶ P)
    [HasKernel g] (X : Cᵒᵖ)
    [PreservesLimit (parallelPair g 0) (SheafOfModules.evaluation.{v} R X)]
    (y : N.val.obj X) (hy : ((g.val.app X)).hom y = 0) :
    ∃ x : (kernel g).val.obj X, ((kernel.ι g : kernel g ⟶ N).val.app X).hom x = y := by
  let E := SheafOfModules.evaluation.{v} R X
  refine ⟨(PreservesKernel.iso E g).inv.hom ((ModuleCat.kernelIsoKer (E.map g)).inv.hom ⟨y, hy⟩),
    ?_⟩
  have hz := ConcreteCategory.congr_hom (ModuleCat.kernelIsoKer_inv_kernel_ι (E.map g)) ⟨y, hy⟩
  rwa [← PreservesKernel.iso_inv_ι E g] at hz

end DCAG.ModuleKernelSections

namespace DCAG.ClosedImmersion

universe u'

variable {Z U : Scheme.{u'}}

/-- Let `k : Z ⟶ U` be a morphism of schemes and `W` an open of `U`. A section of `𝒪_U` over `W`
that the comorphism of `k` maps to zero is the image of a section of the ideal sheaf of `k` over
`W`. -/
theorem exists_idealSheaf_section (k : Z ⟶ U) (W : U.Opens)
    (y : (SheafOfModules.unit
      (structureSheafRing U.toLocallyRingedSpace.toRingedSpace)).val.obj (.op W))
    (hy : ((SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom k.toLRSHom.toShHom)).val.app (.op W)).hom y = 0) :
    ∃ x : (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom).val.obj (.op W),
      ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom k.toLRSHom.toShHom))).val.app (.op W)).hom x = y :=
  DCAG.ModuleKernelSections.exists_section_of_app_eq_zero _ _ y hy

end DCAG.ClosedImmersion

end
