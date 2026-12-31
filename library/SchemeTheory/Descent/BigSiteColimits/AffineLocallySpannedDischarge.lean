/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/
AffineLocallySpannedDischarge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.BaseChangeComparison

/-!
# The kernel after a base change

## Main results

* `Module.BaseChange.mem_span_image_ker_of_liftBaseChange`: the kernel after a base change is
  spanned by the image of the kernel.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe y v w u t

namespace Module.BaseChange

variable {A Bc : Type*} [CommRing A] [CommRing Bc] [Algebra A Bc]
  {PT NT PW NW : Type*} [AddCommGroup PT] [Module A PT] [AddCommGroup NT] [Module A NT]
  [AddCommGroup PW] [Module A PW] [Module Bc PW] [IsScalarTower A Bc PW]
  [AddCommGroup NW] [Module A NW] [Module Bc NW] [IsScalarTower A Bc NW]

/-- Let `bT : PT → NT` be a surjective `A`-linear map and `bW : PW → NW` a `Bc`-linear map with
compatible maps `PT → PW` and `NT → NW`. If `Bc ⊗[A] PT → PW` is surjective and `Bc ⊗[A] NT → NW` is
injective, then the kernel of `bW` is spanned by the image of the kernel of `bT`. -/
theorem mem_span_image_ker_of_liftBaseChange (bT : PT →ₗ[A] NT) (bW : PW →ₗ[Bc] NW)
    (rP : PT →ₗ[A] PW) (rN : NT →ₗ[A] NW) (hsqb : ∀ p, rN (bT p) = bW (rP p))
    (hP : Function.Surjective (rP.liftBaseChange Bc))
    (hN : Function.Injective (rN.liftBaseChange Bc)) (hbT : Function.Surjective bT) {z : PW}
    (hz : bW z = 0) : z ∈ Submodule.span Bc (rP '' (LinearMap.ker bT : Set PT)) := by
  have key : ∀ u : Bc ⊗[A] LinearMap.ker bT,
      rP.liftBaseChange Bc (LinearMap.lTensor Bc (LinearMap.ker bT).subtype u) ∈
        Submodule.span Bc (rP '' (LinearMap.ker bT : Set PT)) := by
    intro u
    induction u with
    | tmul c k =>
      rw [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.1, k.2, rfl⟩)
    | add u u' hv hv' => rw [map_add, map_add]; exact add_mem hv hv'
  obtain ⟨y, rfl⟩ := hP z
  have h0 : LinearMap.lTensor Bc bT y = 0 := hN (by
    rw [liftBaseChange_comp_lTensor (A := A) (B := Bc) bT bW rP rN hsqb y, hz, map_zero])
  obtain ⟨u, hu⟩ :=
    (lTensor_exact Bc (LinearMap.exact_subtype_ker_map bT) hbT y).1 h0
  exact hu ▸ key u

end Module.BaseChange
