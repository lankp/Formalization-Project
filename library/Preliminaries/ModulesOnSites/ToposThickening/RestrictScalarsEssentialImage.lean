/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Deformation/ToposThickening/RestrictScalarsEssentialImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialImage
public import Preliminaries.ModulesOnSites.ToposThickening.ExtensionDifference

/-!
# The essential image of restriction of scalars along a surjection of sheaves of rings

## Main results

* `Deformation.ToposThickening.essImage_restrictScalars_iff`: for a locally surjective morphism `α :
  R ⟶ S` of sheaves of rings on a site, a sheaf of `R`-modules comes from a sheaf of `S`-modules if
  and only if the kernel of `α` annihilates it.

## References

* [Stacks Project, Lemma 18.29.2 (Tag 08M3)](https://stacks.math.columbia.edu/tag/08M3)
-/

@[expose] public section

open CategoryTheory

universe v u w

namespace Deformation.ToposThickening

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R S : Sheaf J RingCat.{w}} (α : R ⟶ S) [Presheaf.IsLocallySurjective J α.hom]

/-- A sheaf of `R`-modules annihilated by the kernel of a locally surjective morphism `α : R ⟶ S` is
isomorphic to the restriction of scalars of a sheaf of `S`-modules. -/
theorem essImage_restrictScalars_of_smul_eq_zero (M : SheafOfModules.{w} R)
    (hM : ∀ (U : Cᵒᵖ) (a : R.obj.obj U), a ∈ RingHom.ker (α.hom.app U).hom →
      ∀ m : M.val.obj U, a • m = 0) :
    (SheafOfModules.restrictScalars.{w} α).essImage M := by
  obtain ⟨N, e⟩ := descendModule α M (fun U a ha m => hM U a ha m)
  exact ⟨N, ⟨e⟩⟩

/-- A sheaf of `R`-modules is in the essential image of restriction of scalars along a locally
surjective morphism `α : R ⟶ S` if and only if the kernel of `α` annihilates it. -/
theorem essImage_restrictScalars_iff (M : SheafOfModules.{w} R) :
    (SheafOfModules.restrictScalars.{w} α).essImage M ↔
      ∀ (U : Cᵒᵖ) (a : R.obj.obj U), a ∈ RingHom.ker (α.hom.app U).hom →
        ∀ m : M.val.obj U, a • m = 0 := by
  refine ⟨fun hM U a ha m => ?_, essImage_restrictScalars_of_smul_eq_zero α M⟩
  exact DCAG.Sheaves.PushforwardEssentialImage.smul_eq_zero_of_essImage_restrictScalars
    (𝟭 (SheafOfModules.{w} S)) hM U a ha m

end Deformation.ToposThickening

end
