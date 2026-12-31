/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/ExtendScalarsBaseRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.ChangeOfRings.ExtendScalarsRingIso
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.RingHom.Flat

/-!
# Extension of scalars of the base ring, and flatness

## Main definitions

* `RingHom.extendScalarsRingIso`: the isomorphism `S ⊗_R R ≅ S`.

## Main results

* `ModuleCat.ExtendScalars.hom_ext_one_tmul`: an `S`-linear map from `S ⊗_R M` is determined by its
  values at `1 ⊗ m`.
* `ModuleCat.ExtendScalars.injective_map_of_flat`: extension of scalars along a flat ring map
  preserves injectivity.

## References

* [Stacks Project, Tag 00HL](https://stacks.math.columbia.edu/tag/00HL)
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct
open scoped ChangeOfRings

universe u

namespace ModuleCat.ExtendScalars

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

/-- Two `S`-linear maps from `S ⊗_R M` are equal if they agree on the elements `1 ⊗ m`. -/
lemma hom_ext_one_tmul {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}
    {α β : (ModuleCat.extendScalars f).obj M ⟶ N}
    (h : ∀ m : M, α ((1 : S) ⊗ₜ[R,f] m) = β ((1 : S) ⊗ₜ[R,f] m)) : α = β :=
  ModuleCat.ExtendScalars.hom_ext h

/-- The isomorphism `S ⊗_R R ≅ S` sends `s ⊗ r` to `s * f r`. -/
@[simp] lemma objSelfIso_hom_tmul (s : S) (r : R) :
    (RingHom.extendScalarsRingIso f).hom (s ⊗ₜ[R,f] r) = s * f r := by
  let _ := f.toAlgebra
  change (TensorProduct.AlgebraTensorModule.rid R S S) (s ⊗ₜ[R] r) = _
  rw [TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]
  exact (mul_comm ..)

/-- Extension of scalars along a flat ring map preserves injectivity. -/
lemma injective_map_of_flat (hf : f.Flat) {M N : ModuleCat.{u} R} (u : M ⟶ N)
    (hu : Function.Injective u.hom) :
    Function.Injective ((ModuleCat.extendScalars f).map u) := by
  let _ := f.toAlgebra
  have _ : Module.Flat R S := hf
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := S) u.hom hu
  rwa [← LinearMap.baseChange_eq_lTensor] at h

end ModuleCat.ExtendScalars

end
