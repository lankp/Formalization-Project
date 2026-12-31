/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/ExtendScalars/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Localization.BaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Extension of scalars to a localization

For a submonoid `T` of a commutative ring `R`, extension of scalars along `R → Localization T` is
localization of modules at `T`, naturally in the module.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory TensorProduct
open scoped ChangeOfRings

/-- Extension of scalars along `R → Localization T` is localization of modules at `T`. -/
@[ega "0 1.5.4" "partial"]
def extendScalars_iso_localizedModuleFunctor {R : Type u} [CommRing R] (T : Submonoid R) :
    ModuleCat.extendScalars.{u, u, max v u} (algebraMap R (Localization T)) ≅
      ModuleCat.localizedModuleFunctor.{max v u} T := by
  let S := Localization T
  let X := (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)
  have hst : IsScalarTower R S X := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let e : X ≃ₗ[S] S := LinearEquiv.refl S S
  let b : ∀ M : ModuleCat.{max v u} R,
      (ModuleCat.extendScalars.{u, u, max v u} (algebraMap R S)).obj M ≅
        ModuleCat.of S (S ⊗[R] M) := fun M ↦
    (AlgebraTensorModule.congr e (LinearEquiv.refl R M)).toModuleIso
  let E : ∀ M : ModuleCat.{max v u} R, (S ⊗[R] M) ≃ₗ[S] M.localizedModule T := fun M ↦
    (IsLocalizedModule.isBaseChange T S (M.localizedModuleMkLinearMap T)).equiv
  refine NatIso.ofComponents (fun M ↦ b M ≪≫ (E M).toModuleIso)
    fun {M N} f ↦ ModuleCat.ExtendScalars.hom_ext fun m ↦ ?_
  change E N ((1 : S) ⊗ₜ[R] (f.hom m)) =
    ((ModuleCat.localizedModuleFunctor.{max v u} T).map f).hom (E M ((1 : S) ⊗ₜ[R] m))
  simp only [E, IsBaseChange.equiv_tmul, one_smul]
  exact (IsLocalizedModule.map_apply T (M.localizedModuleMkLinearMap T)
    (N.localizedModuleMkLinearMap T) f.hom m).symm
