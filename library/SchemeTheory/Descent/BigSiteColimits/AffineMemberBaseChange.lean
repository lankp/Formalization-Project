/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineMemberBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Base changes and isomorphisms

## Main results

* `Module.BaseChange.bijective_liftBaseChange_of_comm`: a map isomorphic to one that is a base
  change is a base change.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open TensorProduct

namespace Module.BaseChange

/-- In a commutative square of linear maps `r` and `r'` and isomorphisms, if `Bc ⊗[A] MT' → MW'` is
bijective, then so is `Bc ⊗[A] MT → MW`. -/
theorem bijective_liftBaseChange_of_comm
    {A Bc : Type*} [CommRing A] [CommRing Bc] [Algebra A Bc]
    {MT MT' MW MW' : Type*}
    [AddCommGroup MT] [Module A MT] [AddCommGroup MT'] [Module A MT']
    [AddCommGroup MW] [Module A MW] [Module Bc MW] [IsScalarTower A Bc MW]
    [AddCommGroup MW'] [Module A MW'] [Module Bc MW'] [IsScalarTower A Bc MW']
    (r : MT →ₗ[A] MW) (r' : MT' →ₗ[A] MW')
    (δ : MT ≃ₗ[A] MT') (ε : MW ≃ₗ[Bc] MW')
    (hcomm : ∀ n, ε (r n) = r' (δ n))
    (hbij : Function.Bijective (r'.liftBaseChange Bc)) :
    Function.Bijective (r.liftBaseChange Bc) := by
  set d : Bc ⊗[A] MT ≃ₗ[Bc] Bc ⊗[A] MT' := LinearEquiv.baseChange A Bc MT MT' δ with hd
  have key : ∀ z, ε (r.liftBaseChange Bc z) = r'.liftBaseChange Bc (d z) := by
    intro z
    induction z with
    | tmul b n =>
      rw [LinearMap.liftBaseChange_tmul, map_smul, hcomm, hd]
      simp [LinearMap.liftBaseChange_tmul]
    | add z z' hz hz' => simp only [map_add, hz, hz']
  refine ⟨fun z z' hzz' ↦ d.injective (hbij.1 ?_), fun m ↦ ?_⟩
  · rw [← key, ← key, hzz']
  · obtain ⟨y, hy⟩ := hbij.2 (ε m)
    refine ⟨d.symm y, ε.injective ?_⟩
    rw [key, d.apply_symm_apply, hy]

end Module.BaseChange
