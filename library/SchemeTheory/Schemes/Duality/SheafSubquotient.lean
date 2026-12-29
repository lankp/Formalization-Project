/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/SheafSubquotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import SchemeTheory.PropertiesOfSchemes.SubmoduleOpen

/-!
# Subquotients of a module on a scheme

For submodules `N ≤ M` of an `𝒪_X`-module `L`, the quotient `M / N` is a module on `X`, and an
inclusion of pairs `(N, M) ⊆ (N', M')` induces a map `M / N ⟶ M' / N'`. These subquotients compute
homology: the homology of a three term complex `L₁ ⟶ L₂ ⟶ L₃` is the subquotient of `L₂` cut out by
the sectionwise image of the first map inside the sectionwise kernel of the second. A monomorphism
`j : M ⟶ L` carries the submodule lattice of `M` into that of `L` and identifies the subquotients,
so a subquotient of a submodule of `L` is again a subquotient of `L`.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf` carrying its own
`Category` instance, so `N.ι` and a morphism of `X.Modules` compose at two different instances and
class synthesis does not transfer between them. `AlgebraicGeometry.subι` is the inclusion typed at
`X.Modules`, and every composite below is formed from it. For the same reason a goal mentioning the
module underlying a submodule is not type-correct at the transparency `rw` and `simp` use, so
identities between composites are proved as explicit chains of `CategoryTheory.Category.assoc` and
`congrArg` steps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### Inclusions of submodules -/

/-- An isomorphism of modules on a scheme is an epimorphism. -/
lemma epi_of_isIso_modules {M N : X.Modules} (f : M ⟶ N) (hf : IsIso f) : Epi f :=
  have := hf
  ⟨fun a b hab =>
    (Category.id_comp a).symm.trans
      ((congrArg (fun t => t ≫ a) (IsIso.inv_hom_id f).symm).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun t => inv f ≫ t) hab).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (fun t => t ≫ b) (IsIso.inv_hom_id f)).trans
                (Category.id_comp b))))))⟩

/-! ### Sectionwise kernels and images -/

/-- Enlarging a morphism by a further composite enlarges its sectionwise kernel. -/
lemma kernelSubmodule_le_comp {M N P : X.Modules} (a : M ⟶ N) (b : N ⟶ P) :
    DCAG.Algebraization.kernelSubmodule a ≤ DCAG.Algebraization.kernelSubmodule (a ≫ b) := by
  refine SheafOfModules.Submodule.le_iff.mpr
    (PresheafOfModules.Submodule.le_iff.mpr fun U s hs => ?_)
  rw [DCAG.Algebraization.kernelSubmodule_toSubmodule_obj, LinearMap.mem_ker] at hs
  rw [DCAG.Algebraization.kernelSubmodule_toSubmodule_obj, LinearMap.mem_ker]
  have h : ((a ≫ b).val.app U).hom s = (b.val.app U).hom ((a.val.app U).hom s) := rfl
  rw [h, hs, map_zero]

/-- A morphism which is injective on sections may be cancelled from a sectionwise kernel. -/
lemma kernelSubmodule_comp_eq {M N P : X.Modules} (a : M ⟶ N) (b : N ⟶ P)
    (hb : ∀ U : (TopologicalSpace.Opens X)ᵒᵖ, Function.Injective ((b.val.app U).hom)) :
    DCAG.Algebraization.kernelSubmodule (a ≫ b) = DCAG.Algebraization.kernelSubmodule a := by
  refine le_antisymm ?_ (kernelSubmodule_le_comp a b)
  refine SheafOfModules.Submodule.le_iff.mpr
    (PresheafOfModules.Submodule.le_iff.mpr fun U s hs => ?_)
  rw [DCAG.Algebraization.kernelSubmodule_toSubmodule_obj, LinearMap.mem_ker] at hs
  rw [DCAG.Algebraization.kernelSubmodule_toSubmodule_obj, LinearMap.mem_ker]
  refine hb U ?_
  rw [map_zero]
  exact hs

/-- The corestriction of the categorical kernel into the sectionwise kernel is an epimorphism. -/
instance epi_kernelSubmoduleCorestrict {M N : X.Modules} (f : M ⟶ N) :
    Epi (DCAG.Algebraization.kernelSubmoduleCorestrict f) :=
  epi_of_isIso_modules _ (DCAG.Algebraization.kernelSubmoduleIso f).isIso_inv

end AlgebraicGeometry

end
