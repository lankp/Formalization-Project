/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAffineCotangent/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.Locality

/-!
# Sections of the ideal sheaf of a morphism

Let `f : A ⟶ B` be a morphism of schemes. The sections of its ideal sheaf over an open `O` of `B`
are the kernel of `Γ(B, O) ⟶ Γ(A, f⁻¹O)`.

## Main results

* `DCAG.Conormal.AffineCotangent.Sections.exists_section_of_app_eq_zero`: a section that a morphism
  of sheaves of modules sends to zero comes from the kernel.
* `DCAG.Conormal.AffineCotangent.Sections.exists_idealSheaf_section_iff_mem_ker`: the sections of
  the ideal sheaf.
* `DCAG.Conormal.AffineCotangent.Sections.exists_idealSheaf_section_iff_mem_ker_ideal`: over an
  affine open, for `f` quasi-compact, they are the ideal of `f.ker`.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe v u₁ v₁ u

namespace DCAG.Conormal.AffineCotangent.Sections

/-! ### Sections of a kernel of sheaves of modules -/

/-- The evaluation of sheaves of modules at an object preserves zero morphisms. -/
instance evaluationPreservesZeroMorphisms {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} (X : Cᵒᵖ) :
    (SheafOfModules.evaluation R X).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- A section that a morphism of sheaves of modules sends to zero comes from a section of its
kernel. -/
theorem exists_section_of_app_eq_zero {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} {M N : SheafOfModules.{v} R}
    (g : M ⟶ N) (X : Cᵒᵖ) (r : M.val.obj X) (hr : (g.val.app X).hom r = 0) :
    ∃ y : (kernel g).val.obj X, (kernel.ι g).val.app X y = r := by
  set G := SheafOfModules.evaluation R X with hG
  have hcomp : G.map (kernel.ι g) =
      (PreservesKernel.iso G g).hom ≫ kernel.ι (G.map g) := by
    rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]
  have hinv : ∀ z, (PreservesKernel.iso G g).hom.hom
      ((PreservesKernel.iso G g).inv.hom z) = z :=
    fun z ↦ congr($((PreservesKernel.iso G g).inv_hom_id).hom z)
  refine ⟨((PreservesKernel.iso G g).inv.hom
    ((ModuleCat.kernelIsoKer (G.map g)).inv.hom ⟨r, hr⟩)), ?_⟩
  refine Eq.trans (congr($(hcomp).hom _)) ?_
  refine Eq.trans (congrArg (kernel.ι (G.map g)).hom (hinv _)) ?_
  exact congr($(ModuleCat.kernelIsoKer_inv_kernel_ι (G.map g)).hom (⟨r, hr⟩ : LinearMap.ker _))

/-- A morphism of sheaves of modules sends the sections of its kernel to zero. -/
theorem app_kernel_section_eq_zero {C : Type u₁} [Category.{v₁} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}} {M N : SheafOfModules.{v} R}
    (g : M ⟶ N) (X : Cᵒᵖ) (y : (kernel g).val.obj X) :
    (g.val.app X).hom ((kernel.ι g).val.app X y) = 0 :=
  congr($(kernel.condition g).val.app X y)

/-! ### The ideal sheaf of a morphism of schemes -/

variable {A B : Scheme.{u}} (f : A ⟶ B) (O : B.Opens)

/-- The map `Γ(B, O) ⟶ Γ(A, f⁻¹O)` sends the sections of the ideal sheaf to zero. -/
theorem app_idealSheaf_section_eq_zero
    (x : (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.obj (.op O)) :
    (f.app O).hom ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
      (structureSheafHom f.toLRSHom.toShHom))).val.app (.op O) x) = 0 :=
  app_kernel_section_eq_zero _ (.op O) x

/-- A section `r` of `𝒪_B` over `O` comes from the ideal sheaf of `f` if and only if its image in
`Γ(A, f⁻¹O)` is zero. -/
theorem exists_idealSheaf_section_iff (r : Γ(B, O)) :
    (∃ x : (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.obj (.op O),
        (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom f.toLRSHom.toShHom))).val.app (.op O) x = r) ↔
      (f.app O).hom r = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact app_idealSheaf_section_eq_zero f O x
  · intro hr
    -- The morphism is named rather than left to unification: at the ideal sheaf the two
    -- spellings of the category of modules make `_` resolve in the wrong one.
    exact exists_section_of_app_eq_zero
      (g := SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f.toLRSHom.toShHom))
      (.op O) r hr

/-- The sections of the ideal sheaf of `f` over `O` are the kernel of `Γ(B, O) ⟶ Γ(A, f⁻¹O)`. -/
theorem exists_idealSheaf_section_iff_mem_ker (r : Γ(B, O)) :
    (∃ x : (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.obj (.op O),
        (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom f.toLRSHom.toShHom))).val.app (.op O) x = r) ↔
      r ∈ RingHom.ker (f.app O).hom :=
  exists_idealSheaf_section_iff f O r

/-- For `f` quasi-compact, the sections of its ideal sheaf over an affine open `O` are the ideal of
`f.ker` at `O`. -/
theorem exists_idealSheaf_section_iff_mem_ker_ideal [QuasiCompact f] (hO : IsAffineOpen O)
    (r : Γ(B, O)) :
    (∃ x : (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.obj (.op O),
        (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom f.toLRSHom.toShHom))).val.app (.op O) x = r) ↔
      r ∈ f.ker.ideal ⟨O, hO⟩ := by
  rw [exists_idealSheaf_section_iff_mem_ker, f.ker_apply ⟨O, hO⟩]

end DCAG.Conormal.AffineCotangent.Sections
