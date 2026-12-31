/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/ExtendScalarsAlongSurjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Extension of scalars along a surjection

Let `f : R →+* S` be a surjective homomorphism of commutative rings and `M` an `R`-module
annihilated by the kernel of `f`. Then `M ⟶ S ⊗_R M`, `m ↦ 1 ⊗ m`, is bijective.

## Main results

* `DCAG.ModuleCat.bijective_one_tmul`: the map `m ↦ 1 ⊗ m` is bijective.
* `DCAG.ModuleCat.isIso_extendRestrictScalarsAdj_unit_app`: the unit of extension and restriction of
  scalars is an isomorphism at `M`.
* `DCAG.ModuleCat.isIso_of_isIso_extendScalars_map`: extension of scalars along `f` reflects
  isomorphisms between modules annihilated by the kernel of `f`.
-/

@[expose] public section

open CategoryTheory TensorProduct
open scoped ChangeOfRings

universe v u

namespace DCAG.ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- If the kernel of `f` annihilates `M`, then two elements of `R` with the same image under `f` act
on `M` in the same way. -/
theorem smul_eq_smul_of_apply_eq (hM : ∀ a ∈ RingHom.ker f, ∀ m : M, a • m = 0)
    {a b : R} (hab : f a = f b) (m : M) : a • m = b • m := by
  have h : (a - b) • m = 0 := hM _ (by simp [RingHom.mem_ker, hab]) m
  rwa [sub_smul, sub_eq_zero] at h

/-- If `f : R →+* S` is surjective and its kernel annihilates `M`, then `m ↦ 1 ⊗ m` is a bijection
from `M` to `S ⊗_R M`. -/
theorem bijective_one_tmul (hf : Function.Surjective f)
    (hM : ∀ a ∈ RingHom.ker f, ∀ m : M, a • m = 0) :
    Function.Bijective (fun m : M => (1 : S) ⊗ₜ[R,f] m) := by
  let inst : Module R S := Module.compHom S f
  have hsmul : ∀ (r : R) (s : S), r • s = f r * s := fun _ _ => rfl
  obtain ⟨g, hfg⟩ : ∃ g : S → R, ∀ s, f (g s) = s :=
    ⟨Function.surjInv hf, fun s => Function.surjInv_eq hf s⟩
  let b : S →ₗ[R] M →ₗ[R] M :=
    { toFun := fun s => g s • LinearMap.id
      map_add' := fun s t => by
        ext m
        change g (s + t) • m = g s • m + g t • m
        rw [← add_smul]
        exact smul_eq_smul_of_apply_eq f hM (by rw [hfg, map_add, hfg, hfg]) m
      map_smul' := fun r s => by
        ext m
        change g (r • s) • m = r • (g s • m)
        rw [smul_smul]
        exact smul_eq_smul_of_apply_eq f hM (by rw [hfg, map_mul, hfg, hsmul]) m }
  have hb : ∀ m : M, TensorProduct.lift b ((1 : S) ⊗ₜ[R,f] m) = m := fun m => by
    change g (1 : S) • m = m
    rw [smul_eq_smul_of_apply_eq f hM (a := g 1) (b := 1) (by rw [hfg, map_one]) m, one_smul]
  refine ⟨Function.LeftInverse.injective hb, fun x => ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
      exact ⟨g s • m, (TensorProduct.smul_tmul (g s) (1 : S) m).symm.trans
        (congrArg (· ⊗ₜ[R,f] m) (by rw [hsmul, mul_one, hfg]))⟩
  | add x y hx hy =>
      obtain ⟨mx, rfl⟩ := hx
      obtain ⟨my, rfl⟩ := hy
      exact ⟨mx + my, TensorProduct.tmul_add _ _ _⟩

/-- If `f` is surjective and its kernel annihilates `M`, then the unit of extension and restriction
of scalars is bijective at `M`. -/
theorem bijective_unit_app (hf : Function.Surjective f) (M : ModuleCat.{u} R)
    (hM : ∀ a ∈ RingHom.ker f, ∀ m : M, a • m = 0) :
    Function.Bijective ((ModuleCat.extendRestrictScalarsAdj f).unit.app M) :=
  bijective_one_tmul f hf hM

/-- If `f` is surjective and its kernel annihilates `M`, then the unit of extension and restriction
of scalars is an isomorphism at `M`. -/
theorem isIso_extendRestrictScalarsAdj_unit_app (hf : Function.Surjective f)
    (M : ModuleCat.{u} R) (hM : ∀ a ∈ RingHom.ker f, ∀ m : M, a • m = 0) :
    IsIso ((ModuleCat.extendRestrictScalarsAdj f).unit.app M) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  exact bijective_unit_app f hf M hM

/-- Extension of scalars along a surjection reflects isomorphisms between modules annihilated by its
kernel. -/
theorem isIso_of_isIso_extendScalars_map (hf : Function.Surjective f)
    {M N : ModuleCat.{u} R} (g : M ⟶ N)
    (hM : ∀ a ∈ RingHom.ker f, ∀ m : M, a • m = 0)
    (hN : ∀ a ∈ RingHom.ker f, ∀ n : N, a • n = 0)
    (hg : IsIso ((ModuleCat.extendScalars f).map g)) : IsIso g := by
  have := isIso_extendRestrictScalarsAdj_unit_app f hf M hM
  have := isIso_extendRestrictScalarsAdj_unit_app f hf N hN
  have : IsIso ((ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f).map g) := by
    rw [Functor.comp_map]
    infer_instance
  exact IsIso.of_isIso_fac_right ((ModuleCat.extendRestrictScalarsAdj f).unit.naturality g)

end DCAG.ModuleCat

end
