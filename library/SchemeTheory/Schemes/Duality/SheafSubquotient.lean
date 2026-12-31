/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/SheafSubquotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import SchemeTheory.PropertiesOfSchemes.SubmoduleOpen

/-!
# Kernels of compositions of morphisms of modules

For morphisms `a : M ⟶ N` and `b : N ⟶ P` of modules on a scheme, the kernel of `a` as a submodule
of `M` is contained in the kernel of `a ≫ b`, with equality if `b` is injective on sections.

## Main results

* `AlgebraicGeometry.kernelSubmodule_le_comp`, `AlgebraicGeometry.kernelSubmodule_comp_eq`: the
  inclusion and the equality.
* `AlgebraicGeometry.epi_kernelSubmoduleCorestrict`: the kernel maps onto the submodule.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The kernel of `a` is contained in the kernel of `a ≫ b`. -/
lemma kernelSubmodule_le_comp {M N P : X.Modules} (a : M ⟶ N) (b : N ⟶ P) :
    DCAG.Algebraization.kernelSubmodule a ≤ DCAG.Algebraization.kernelSubmodule (a ≫ b) := by
  refine SheafOfModules.Submodule.le_iff.mpr
    (PresheafOfModules.Submodule.le_iff.mpr fun U s hs ↦ ?_)
  rw [DCAG.Algebraization.kernelSubmodule_toSubmodule_obj, LinearMap.mem_ker] at hs ⊢
  exact (congrArg (b.val.app U).hom hs).trans (map_zero _)

/-- The kernels of `a` and `a ≫ b` are equal if `b` is injective on sections. -/
lemma kernelSubmodule_comp_eq {M N P : X.Modules} (a : M ⟶ N) (b : N ⟶ P)
    (hb : ∀ U : (TopologicalSpace.Opens X)ᵒᵖ, Function.Injective (b.val.app U).hom) :
    DCAG.Algebraization.kernelSubmodule (a ≫ b) = DCAG.Algebraization.kernelSubmodule a := by
  refine le_antisymm (SheafOfModules.Submodule.le_iff.mpr
    (PresheafOfModules.Submodule.le_iff.mpr fun U s hs ↦ ?_)) (kernelSubmodule_le_comp a b)
  rw [DCAG.Algebraization.kernelSubmodule_toSubmodule_obj, LinearMap.mem_ker] at hs ⊢
  exact hb U (hs.trans (map_zero _).symm)

/-- The morphism from the kernel of `f` to the kernel as a submodule is an epimorphism. -/
instance epi_kernelSubmoduleCorestrict {M N : X.Modules} (f : M ⟶ N) :
    Epi (DCAG.Algebraization.kernelSubmoduleCorestrict f) :=
  have h : IsIso (C := X.Modules) (DCAG.Algebraization.kernelSubmoduleCorestrict f) :=
    (DCAG.Algebraization.kernelSubmoduleIso f).isIso_inv
  @IsIso.epi_of_iso _ _ _ _ _ h

end AlgebraicGeometry
