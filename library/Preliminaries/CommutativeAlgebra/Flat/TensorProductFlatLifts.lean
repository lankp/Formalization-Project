/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/TensorProductFlatLifts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.RingHom.Flat

/-!
# Flatness of a map of tensor products

## Main results

* `RingHom.Flat.tensorProduct_of_flat_lifts`: let `R₀ → R'` be flat, `A'` and `C'` `R'`-algebras
  over `R₀`-algebras `A₀` and `C₀`. If `A₀ ⊗_{R₀} R' → A'` and `C₀ ⊗_{R₀} R' → C'` are flat, then so
  is `A₀ ⊗_{R₀} C₀ → A' ⊗_{R'} C'`.

## References

* [Stacks Project, Tag 08HW](https://stacks.math.columbia.edu/tag/08HW)
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace RingHom.Flat

universe u v

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Ring maps out of a tensor product agree when they agree on pure tensors. -/
private theorem ringHom_tensorProduct_ext {R M N S : Type*} [CommRing R] [CommRing M]
    [CommRing N] [CommRing S] [Algebra R M] [Algebra R N] {f g : (M ⊗[R] N) →+* S}
    (h : ∀ m n, f (m ⊗ₜ[R] n) = g (m ⊗ₜ[R] n)) : f = g :=
  RingHom.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m n => exact h m n
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- If `A₀ ⊗_{R₀} R' → A'` is flat, then so is the `R'`-algebra map `R' ⊗_{R₀} A₀ → A'`. -/
private theorem lift_ofId_of_flat {R₀ A₀ R' A' : Type*} [CommRing R₀] [CommRing A₀] [CommRing R']
    [CommRing A'] [Algebra R₀ A₀] [Algebra R₀ R'] [Algebra R₀ A'] [Algebra R' A']
    [IsScalarTower R₀ R' A'] {f : A₀ →ₐ[R₀] A'}
    (hf : RingHom.Flat (Algebra.TensorProduct.lift f
      (IsScalarTower.toAlgHom R₀ R' A') fun _ _ ↦ Commute.all _ _).toRingHom) :
    (Algebra.TensorProduct.lift (Algebra.ofId R' A') f fun _ _ ↦ Commute.all _ _).Flat := by
  convert RingHom.Flat.comp
    (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm R₀ R' A₀).bijective) hf
  refine ringHom_tensorProduct_ext fun r a ↦ ?_
  have h : Algebra.TensorProduct.lift (Algebra.ofId R' A') f (fun _ _ ↦ Commute.all _ _) (r ⊗ₜ a) =
      Algebra.TensorProduct.lift f (IsScalarTower.toAlgHom R₀ R' A') (fun _ _ ↦ Commute.all _ _)
        (a ⊗ₜ r) := by
    simp [Algebra.ofId_apply, mul_comm]
  exact h

/-- Let `R₀ → R'` be flat and let `A₀ → A'` and `C₀ → C'` be maps of `R₀`-algebras to `R'`-algebras.
If `A₀ ⊗_{R₀} R' → A'` and `C₀ ⊗_{R₀} R' → C'` are flat, then so is
`A₀ ⊗_{R₀} C₀ → A' ⊗_{R'} C'`. -/
theorem tensorProduct_of_flat_lifts
    {R₀ A₀ C₀ : Type u} {R' A' C' : Type v}
    [CommRing R₀] [CommRing A₀] [CommRing C₀] [CommRing R'] [CommRing A'] [CommRing C']
    [Algebra R₀ A₀] [Algebra R₀ C₀] [Algebra R₀ R'] [Algebra R₀ A'] [Algebra R₀ C']
    [Algebra R' A'] [Algebra R' C'] [IsScalarTower R₀ R' A'] [IsScalarTower R₀ R' C']
    (fA : A₀ →ₐ[R₀] A') (fC : C₀ →ₐ[R₀] C')
    (hR' : RingHom.Flat (algebraMap R₀ R'))
    (hA : RingHom.Flat (Algebra.TensorProduct.lift fA
      (IsScalarTower.toAlgHom R₀ R' A') fun _ _ ↦ Commute.all _ _).toRingHom)
    (hC : RingHom.Flat (Algebra.TensorProduct.lift fC
      (IsScalarTower.toAlgHom R₀ R' C') fun _ _ ↦ Commute.all _ _).toRingHom)
    (φ : (A₀ ⊗[R₀] C₀) →+* (A' ⊗[R'] C'))
    (hφ : ∀ (a : A₀) (c : C₀), φ (a ⊗ₜ[R₀] c) = fA a ⊗ₜ[R'] fC c) :
    RingHom.Flat φ := by
  have : Module.Flat R₀ R' := RingHom.flat_algebraMap_iff.mp hR'
  -- `φ` is `A₀ ⊗ C₀ → (R' ⊗ A₀) ⊗_{R₀} C₀ = (R' ⊗ A₀) ⊗_{R'} (R' ⊗ C₀) → A' ⊗ C'`
  let i : A₀ →ₐ[R₀] R' ⊗[R₀] A₀ := Algebra.TensorProduct.includeRight
  have hi : i.Flat := by
    have h : (algebraMap A₀ (A₀ ⊗[R₀] R')).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
    exact h.comp (RingHom.Flat.of_bijective (Algebra.TensorProduct.comm R₀ A₀ R').bijective)
  have hid : (AlgHom.id R₀ C₀).Flat := RingHom.Flat.of_bijective Function.bijective_id
  let e : (R' ⊗[R₀] A₀) ⊗[R₀] C₀ ≃ₐ[R'] (R' ⊗[R₀] A₀) ⊗[R'] (R' ⊗[R₀] C₀) :=
    (Algebra.TensorProduct.cancelBaseChange R₀ R' R' (R' ⊗[R₀] A₀) C₀).symm
  let gA := Algebra.TensorProduct.lift (Algebra.ofId R' A') fA fun _ _ ↦ Commute.all _ _
  let gC := Algebra.TensorProduct.lift (Algebra.ofId R' C') fC fun _ _ ↦ Commute.all _ _
  have h : φ = ((Algebra.TensorProduct.map gA gC).toRingHom.comp e.toRingHom).comp
      (Algebra.TensorProduct.map i (AlgHom.id R₀ C₀)).toRingHom :=
    ringHom_tensorProduct_ext fun a c ↦ by simp [hφ, i, e, gA, gC]
  rw [h]
  exact (RingHom.Flat.tensorProductMap hi hid).comp <|
    (RingHom.Flat.of_bijective e.bijective).comp <|
      RingHom.Flat.tensorProductMap (lift_ofId_of_flat hA) (lift_ofId_of_flat hC)

end RingHom.Flat
