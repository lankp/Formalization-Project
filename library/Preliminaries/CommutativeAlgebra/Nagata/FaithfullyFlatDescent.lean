/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/SmoothDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.CommutativeAlgebra.Localization.InjectiveOfLocalization
public import Preliminaries.CommutativeAlgebra.Nagata.Defs

/-!
# Faithfully flat descent of the N-1 property

## Main results

* `IsN1.of_faithfullyFlat`: a ring with a Noetherian faithfully flat N-1 algebra is N-1.
-/

@[expose] public section

open TensorProduct

/-- For a flat `A`-algebra `B`, the fraction ring of `A` maps to that of `B`, over `A`. -/
private theorem nonempty_algHom_fractionRing (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] : Nonempty (FractionRing A →ₐ[A] FractionRing B) := by
  have hunit (y : nonZeroDivisors A) : IsUnit (algebraMap A (FractionRing B) (y : A)) := by
    have hz (z : B) (hz : algebraMap A B (y : A) * z = 0) : z = 0 :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) y.2 (a₁ := z) (a₂ := 0)
        (by simpa [Algebra.smul_def] using hz)
    rw [IsScalarTower.algebraMap_apply A B (FractionRing B)]
    exact IsLocalization.map_units (FractionRing B)
      (⟨_, hz, fun z h ↦ hz z (by rwa [mul_comm])⟩ : nonZeroDivisors B)
  exact ⟨AlgHom.mk (IsLocalization.lift (M := nonZeroDivisors A) hunit)
    (IsLocalization.lift_eq hunit)⟩

/-- Let `B` be a Noetherian faithfully flat `A`-algebra. If `B` is N-1, then so is `A`. -/
theorem IsN1.of_faithfullyFlat (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [IsNoetherianRing B] (hB : IsN1 B) : IsN1 A := by
  obtain ⟨ι⟩ := nonempty_algHom_fractionRing A B
  let ψ : B ⊗[A] FractionRing A →ₐ[B] FractionRing B :=
    Algebra.TensorProduct.lift (Algebra.ofId B (FractionRing B)) ι fun _ _ ↦ Commute.all _ _
  have hψ : Function.Injective ψ :=
    injective_of_isLocalization_of_injective
      (M := Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) ψ.toRingHom
      (fun x ↦ ψ.commutes x) (IsLocalization.injective (FractionRing B) le_rfl)
  set A' := integralClosure A (FractionRing A) with hA'
  let ν : B ⊗[A] ↥A' →ₗ[B] B ⊗[A] FractionRing A :=
    LinearMap.baseChange B (Subalgebra.val A').toLinearMap
  have hν : Function.Injective ν := by
    simp [ν, LinearMap.baseChange_eq_lTensor]
  have hmem : ∀ z : B ⊗[A] ↥A', ψ (ν z) ∈ integralClosure B (FractionRing B) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul b a =>
        have ha : IsIntegral B (ι (a : FractionRing A)) :=
          (IsIntegral.map ι a.2).tower_top
        simpa [ν, ψ] using Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ b) ha
    | add x y hx hy => simpa only [map_add] using Subalgebra.add_mem _ hx hy
  have : Module.Finite B ↥(integralClosure B (FractionRing B)) := hB
  let θ : B ⊗[A] ↥A' →ₗ[B] ↥(integralClosure B (FractionRing B)) :=
    { toFun := fun z ↦ ⟨ψ (ν z), hmem z⟩
      map_add' := fun x y ↦ Subtype.ext (by simp)
      map_smul' := fun b x ↦ Subtype.ext (by simp) }
  have : Module.Finite B (B ⊗[A] ↥A') :=
    Module.Finite.of_injective θ fun x y hxy ↦ hν (hψ (Subtype.ext_iff.mp hxy))
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (T := B) (M := ↥A')
