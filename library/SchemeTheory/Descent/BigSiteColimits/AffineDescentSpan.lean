/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineDescentSpan.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Cancellation of base changes

Let `D` be the tensor product of the `A`-algebras `B` and `C`, and `N` a `C`-module. Then
`D ⊗[C] N = B ⊗[A] N`. The two maps to `D` are given separately, since `B = C` is allowed.

## Main results

* `Module.Descent.exists_cancelBaseChange`: this isomorphism.
* `Module.Descent.exists_cancelBaseChange_pi`: the same for finite families of algebras and modules.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 0238](https://stacks.math.columbia.edu/tag/0238)
-/

@[expose] public section

open TensorProduct

namespace Module.Descent

/-- Let `ψ : B ⊗[A] C ≃ D` be an isomorphism of rings and `Nv` the base change of the `C`-module `N`
along `C → D`. Then `B ⊗[A] N ≃ Nv` by `b ⊗ n ↦ v₁ b • ρ n`. -/
theorem exists_cancelBaseChange
    (A B C D : Type*) [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra C D]
    {N : Type*} [AddCommGroup N] [Module A N] [Module C N] [IsScalarTower A C N]
    {Nv : Type*} [AddCommGroup Nv] [Module A Nv] [Module C Nv] [Module D Nv]
    [IsScalarTower A C Nv] [IsScalarTower C D Nv]
    (v₁ : B →+* D) (ψ : B ⊗[A] C ≃+* D)
    (hv₁ : ∀ b : B, ψ (b ⊗ₜ[A] (1 : C)) = v₁ b)
    (hv₂ : ∀ c : C, ψ ((1 : B) ⊗ₜ[A] c) = algebraMap C D c)
    (ρ : N →ₗ[C] Nv) (hρ : Function.Bijective (ρ.liftBaseChange D)) :
    ∃ e : B ⊗[A] N ≃ₗ[A] Nv, ∀ (b : B) (n : N), e (b ⊗ₜ[A] n) = v₁ b • ρ n := by
  let φ : C ⊗[A] B ≃ₗ[C] D :=
    ((Algebra.TensorProduct.comm A C B).toRingEquiv.trans ψ).toAddEquiv.toLinearEquiv fun c x ↦ by
      change ψ (Algebra.TensorProduct.comm A C B (c • x)) =
        c • ψ (Algebra.TensorProduct.comm A C B x)
      rw [Algebra.smul_def, map_mul, map_mul, Algebra.smul_def c]
      exact congrArg (· * _) (hv₂ c)
  let e : N ⊗[A] B ≃ₗ[C] Nv :=
    (AlgebraTensorModule.cancelBaseChange A C C N B).symm ≪≫ₗ
      TensorProduct.congr (.refl C N) φ ≪≫ₗ TensorProduct.comm C N D ≪≫ₗ
        (LinearEquiv.ofBijective _ hρ).restrictScalars C
  refine ⟨TensorProduct.comm A B N ≪≫ₗ e.restrictScalars A, fun b n ↦ ?_⟩
  change ρ.liftBaseChange D (ψ (b ⊗ₜ[A] (1 : C)) ⊗ₜ[C] n) = _
  rw [hv₁, LinearMap.liftBaseChange_tmul]

/-- Let `ψ i k : B i ⊗[A] C k ≃ D i k` be isomorphisms of rings for finitely many `i` and `k`, and
let `Mv i k` be the base change of the `C k`-module `M k` along `C k → D i k`. Then
`(∏ i, B i) ⊗[A] ∏ k, M k ≃ ∏ i k, Mv i k` by `s ⊗ u ↦ v i k (s i) • ρ i k (u k)`. -/
theorem exists_cancelBaseChange_pi
    (A : Type*) [CommRing A] {ι κ : Type*} [Finite ι] [Finite κ]
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (C : κ → Type*) [∀ k, CommRing (C k)] [∀ k, Algebra A (C k)]
    (D : ι → κ → Type*) [∀ i k, CommRing (D i k)] [∀ i k, Algebra (C k) (D i k)]
    {M : κ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module A (M k)] [∀ k, Module (C k) (M k)]
    [∀ k, IsScalarTower A (C k) (M k)]
    {Mv : ι → κ → Type*} [∀ i k, AddCommGroup (Mv i k)] [∀ i k, Module A (Mv i k)]
    [∀ i k, Module (C k) (Mv i k)] [∀ i k, Module (D i k) (Mv i k)]
    [∀ i k, IsScalarTower A (C k) (Mv i k)] [∀ i k, IsScalarTower (C k) (D i k) (Mv i k)]
    (v : ∀ i k, B i →+* D i k) (ψ : ∀ i k, B i ⊗[A] C k ≃+* D i k)
    (hv : ∀ (i : ι) (k : κ) (b : B i), ψ i k (b ⊗ₜ[A] (1 : C k)) = v i k b)
    (hw : ∀ (i : ι) (k : κ) (c : C k), ψ i k ((1 : B i) ⊗ₜ[A] c) = algebraMap (C k) (D i k) c)
    (ρ : ∀ i k, M k →ₗ[C k] Mv i k)
    (hρ : ∀ i k, Function.Bijective ((ρ i k).liftBaseChange (D i k))) :
    ∃ e : (∀ i, B i) ⊗[A] (∀ k, M k) ≃ₗ[A] (∀ i k, Mv i k),
      ∀ (s : ∀ i, B i) (u : ∀ k, M k) (i : ι) (k : κ),
        e (s ⊗ₜ[A] u) i k = v i k (s i) • ρ i k (u k) := by
  classical
  have _ := Fintype.ofFinite ι
  have _ := Fintype.ofFinite κ
  have key : ∀ (i : ι) (k : κ), ∃ f : B i ⊗[A] M k ≃ₗ[A] Mv i k,
      ∀ (b : B i) (m : M k), f (b ⊗ₜ[A] m) = v i k b • ρ i k m := fun i k ↦
    exists_cancelBaseChange A (B i) (C k) (D i k) (v i k) (ψ i k) (hv i k) (hw i k)
      (ρ i k) (hρ i k)
  choose F hF using key
  let split : (∀ i, B i) ⊗[A] (∀ k, M k) ≃ₗ[A] ∀ i k, B i ⊗[A] M k :=
    ((TensorProduct.comm A (∀ i, B i) (∀ k, M k)).trans
      ((TensorProduct.piRight A A (∀ k, M k) B).trans
        (LinearEquiv.piCongrRight fun i ↦
          TensorProduct.comm A (∀ k, M k) (B i)))).trans
      (LinearEquiv.piCongrRight fun i ↦ TensorProduct.piRight A A (B i) M)
  have hsplit : ∀ (s : ∀ i, B i) (u : ∀ k, M k) (i : ι) (k : κ),
      split (s ⊗ₜ[A] u) i k = s i ⊗ₜ[A] u k := fun _ _ _ _ ↦ rfl
  refine ⟨split.trans
    (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.piCongrRight fun k ↦ F i k),
    fun s u i k ↦ ?_⟩
  change F i k (split (s ⊗ₜ[A] u) i k) = v i k (s i) • ρ i k (u k)
  rw [hsplit, hF]

end Module.Descent
