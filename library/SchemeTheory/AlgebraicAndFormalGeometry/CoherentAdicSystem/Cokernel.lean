/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/Cokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.SheavesOfModules.Coherent
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.Adjunction
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.AffineSections
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.LocalSections
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent

/-!
# Cokernels of inverse systems of modules

## References

* [Stacks Project, Tag 087X](https://stacks.math.columbia.edu/tag/087X)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Algebraization

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Coherent

section Annihilation

variable {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ) {M N : X.Modules}

/-- A morphism is zero on `I ^ n M` if it is zero on the products `a • y` of sections on affine
opens. -/
theorem idealPowerMultiple_ι_comp_eq_zero_of_app_smul (g : M ⟶ N)
    (h : ∀ U : X.affineOpens, ∀ a ∈ I.ideal U ^ n, ∀ y : Γ(M, U), g.app U.1 (a • y) = 0) :
    (idealPowerMultiple I n M).ι ≫ g = (0 : _ ⟶ N) := by
  have hker : idealPowerMultiple I n M ≤ kernelSubmodule g := by
    refine (idealPowerMultiple_le_iff I n M _).2 fun U ↦ ?_
    rw [kernelSubmodule_toSubmodule_obj]
    exact Submodule.smul_le.2 fun a ha y _ ↦ h U a ha y
  refine Scheme.Modules.hom_ext _ _ fun V ↦ ?_
  ext x
  have hx := hker (op V) x.property
  rw [kernelSubmodule_toSubmodule_obj] at hx
  exact hx

end Annihilation

section Levelwise

variable {X : Scheme.{u}} {F G : ℕᵒᵖ ⥤ X.Modules}

/-- The cokernel of a morphism of inverse systems is the cokernel in each degree. -/
def cokernelObjIso (f : F ⟶ G) (n : ℕᵒᵖ) :
    (cokernel f).obj n ≅ cokernel (f.app n) :=
  PreservesCokernel.iso ((evaluation ℕᵒᵖ X.Modules).obj n) f

/-- `cokernelObjIso` respects the projections to the cokernels. -/
theorem app_comp_cokernelObjIso_hom (f : F ⟶ G) (n : ℕᵒᵖ) :
    (cokernel.π f).app n ≫ (cokernelObjIso f n).hom = cokernel.π (f.app n) :=
  PreservesCokernel.π_iso_hom ((evaluation ℕᵒᵖ X.Modules).obj n) f

/-- The projection to the cokernel of a morphism of inverse systems is an epimorphism in each
degree. -/
instance epi_cokernel_π_app (f : F ⟶ G) (n : ℕᵒᵖ) : Epi ((cokernel.π f).app n) := by
  have h : cokernel.π (f.app n) ≫ (cokernelObjIso f n).inv = (cokernel.π f).app n := by
    rw [← app_comp_cokernelObjIso_hom f n, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← h]
  infer_instance

end Levelwise

end DCAG.Coherent
