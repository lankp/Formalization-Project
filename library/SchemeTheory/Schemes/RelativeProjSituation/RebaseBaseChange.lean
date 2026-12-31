/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/RebaseBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.RingTheory.IsTensorProduct

/-!
# Base change along a pushout of rings

Let `D = S ⊗_R C`. If a `C`-linear map `M ⟶ N` exhibits the `D`-module `N` as `S ⊗_R M`, then it
exhibits `N` as `D ⊗_C M`.

## Main results

* `DCAG.RelativeProj.isBaseChange_of_isPushout`
-/

@[expose] public section

open TensorProduct

namespace DCAG.RelativeProj

/-- If `D = S ⊗_R C` and the
`C`-linear map `f : M ⟶ N` exhibits `N` as `S ⊗_R M`, then it exhibits `N` as `D ⊗_C M`. -/
theorem isBaseChange_of_isPushout
    {R S C D M N : Type*} [CommRing R] [CommRing S] [CommRing C] [CommRing D]
    [Algebra R S] [Algebra R C] [Algebra R D] [Algebra S D] [Algebra C D]
    [IsScalarTower R S D] [IsScalarTower R C D] [Algebra.IsPushout R S C D]
    [AddCommGroup M] [Module R M] [Module C M] [IsScalarTower R C M]
    [AddCommGroup N] [Module R N] [Module S N] [Module C N] [Module D N]
    [IsScalarTower R S N] [IsScalarTower R C N] [IsScalarTower S D N] [IsScalarTower C D N]
    (f : M →ₗ[C] N) (hf : IsBaseChange S (f.restrictScalars R)) : IsBaseChange D f := by
  let e := Algebra.IsPushout.cancelBaseChange R S C D M
  let l := LinearMap.liftBaseChange D f
  have he (x : S ⊗[R] M) : l (e.symm x) = hf.equiv x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s m =>
      change l ((Algebra.IsPushout.cancelBaseChange R S C D M).symm (s ⊗ₜ[R] m)) = _
      rw [Algebra.IsPushout.cancelBaseChange_symm_tmul, LinearMap.liftBaseChange_tmul,
        IsBaseChange.equiv_tmul, IsScalarTower.algebraMap_smul]
      rfl
  have hl : (l : D ⊗[C] M → N) = hf.equiv ∘ e := funext fun x ↦ by simpa using he (e x)
  exact IsBaseChange.of_equiv
    (LinearEquiv.ofBijective l (hl ▸ hf.equiv.bijective.comp e.bijective))
    (LinearMap.liftBaseChange_one_tmul D f)

end DCAG.RelativeProj
