/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
public import Mathlib.RingTheory.TensorProduct.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.Limits.SectionsColimitDescent
public import StacksFrontier.RingTheory.Flat.DirectLimit

/-!
# Tensor products with a filtered colimit of algebras

Let `A` be the filtered colimit of `R`-algebras `G j`, and let `H` be an `R`-module.  Then
`A ⊗_R H` is the filtered colimit of the modules `G j ⊗_R H`.  Hence, if the modules `N j` over
`G j` and `P` over `A` are base changes of `H`, compatibly, then `P` is the filtered colimit of the
`N j`.

## Main results

* `Stacks.IsStagesColimit.flat`: a filtered colimit of flat algebras is flat.
* `Stacks.IsStagesColimit.rTensor`: the filtered colimit of the `G j ⊗_R H`.
* `Stacks.IsStagesColimit.of_linearEquiv_tensor`: the filtered colimit of base changes.

## References

* [Lan26m] P. Lank, Lemma 2.15.
* [Stacks] The Stacks Project, Tag 05UT.

## Tags

filtered colimit, tensor product
-/

public section

open TensorProduct

namespace Stacks.IsStagesColimit

variable {J : Type*} [Preorder J] [IsDirectedOrder J] [Nonempty J] {R : Type*} [CommRing R]
  {G : J → Type*} [∀ j, CommRing (G j)] [∀ j, Algebra R (G j)] {A : Type*} [CommRing A]
  [Algebra R A] {f : ∀ i j, i ≤ j → G i →ₐ[R] G j} {φ : ∀ j, G j →ₐ[R] A}
  (H : Type*) [AddCommGroup H] [Module R H]

omit [IsDirectedOrder J] [Nonempty J] in
/-- The transition maps of `R`-algebras form a directed system of `R`-modules. -/
private theorem directedSystem (hf : ∀ j x, f j j le_rfl x = x)
    (hf' : ∀ i j k (h : i ≤ j) (h' : j ≤ k) x, f j k h' (f i j h x) = f i k (h.trans h') x) :
    DirectedSystem G fun i j hij ↦ (f i j hij).toLinearMap :=
  ⟨hf, fun _ _ _ h h' x ↦ hf' _ _ _ h h' x⟩

/-- If `A` is the filtered colimit of the `R`-algebras `G j`, then `A` is isomorphic to Mathlib's
direct limit of the `R`-modules `G j`. -/
theorem exists_linearEquiv_directLimit [DecidableEq J]
    (h : IsStagesColimit (fun i j hij x ↦ f i j hij x) (fun j x ↦ φ j x)) :
    ∃ e : Module.DirectLimit G (fun i j hij ↦ (f i j hij).toLinearMap) ≃ₗ[R] A,
      ∀ j x, e (Module.DirectLimit.of R J G _ j x) = φ j x := by
  let ℓ := Module.DirectLimit.lift R J G (fun i j hij ↦ (f i j hij).toLinearMap)
    (fun j ↦ (φ j).toLinearMap) fun i j hij x ↦ h.ι_trans i j hij x
  have hℓ (j) (x : G j) : ℓ (Module.DirectLimit.of R J G _ j x) = φ j x :=
    Module.DirectLimit.lift_of _ _ _
  refine ⟨.ofBijective ℓ ⟨(injective_iff_map_eq_zero ℓ).2 fun z hz ↦ ?_, fun a ↦ ?_⟩, hℓ⟩
  · obtain ⟨i, x, rfl⟩ := Module.DirectLimit.exists_of z
    obtain ⟨j, hij, hj⟩ := h.exists_trans_eq i x 0 (((hℓ i x).symm.trans hz).trans
      (map_zero _).symm)
    rw [← Module.DirectLimit.of_f (hij := hij)]
    exact (congrArg _ (hj.trans (map_zero _))).trans (map_zero _)
  · obtain ⟨i, x, rfl⟩ := h.exists_stage a
    exact ⟨_, hℓ i x⟩

/-- A filtered colimit of flat `R`-algebras is flat (Stacks 05UT, AxiomMath's
`colimit_flat_of_flat`). -/
theorem flat (hf : ∀ j x, f j j le_rfl x = x)
    (hf' : ∀ i j k (h : i ≤ j) (h' : j ≤ k) x, f j k h' (f i j h x) = f i k (h.trans h') x)
    (h : IsStagesColimit (fun i j hij x ↦ f i j hij x) (fun j x ↦ φ j x))
    [∀ j, Module.Flat R (G j)] : Module.Flat R A := by
  classical
  have := directedSystem hf hf'
  obtain ⟨e, -⟩ := h.exists_linearEquiv_directLimit
  have := colimit_flat_of_flat (R := R) G (fun i j hij ↦ (f i j hij).toLinearMap)
  exact .of_linearEquiv e.symm

/-- If `A` is the filtered colimit of the `R`-algebras `G j`, then `A ⊗_R H` is the filtered colimit
of the `G j ⊗_R H`. -/
theorem rTensor (hf : ∀ j x, f j j le_rfl x = x)
    (hf' : ∀ i j k (h : i ≤ j) (h' : j ≤ k) x, f j k h' (f i j h x) = f i k (h.trans h') x)
    (h : IsStagesColimit (fun i j hij x ↦ f i j hij x) (fun j x ↦ φ j x)) :
    IsStagesColimit (fun i j hij x ↦ (f i j hij).toLinearMap.rTensor H x)
      (fun j x ↦ (φ j).toLinearMap.rTensor H x) := by
  classical
  let F (i j) (hij : i ≤ j) : G i →ₗ[R] G j := (f i j hij).toLinearMap
  have : DirectedSystem G (F · · ·) := directedSystem hf hf'
  obtain ⟨ℓ, hℓ⟩ := h.exists_linearEquiv_directLimit
  let e := (TensorProduct.directLimitLeft F H).symm.trans
    (ℓ.rTensor H)
  have he (j) (x : G j ⊗[R] H) :
      e (Module.DirectLimit.of R J _ (fun i j hij ↦ (F i j hij).rTensor H) j x) =
        (φ j).toLinearMap.rTensor H x := by
    induction x with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul x y => simpa [e] using congrArg (· ⊗ₜ[R] y) (hℓ j x)
  refine ⟨fun i j hij x ↦ ?_, fun z ↦ ?_, fun i x y hxy ↦ ?_⟩
  · rw [← he, ← he]
    exact congrArg e Module.DirectLimit.of_f
  · obtain ⟨j, x, hx⟩ := Module.DirectLimit.exists_of (e.symm z)
    exact ⟨j, x, by rw [← he, hx, e.apply_symm_apply]⟩
  · have hxy' := e.injective (((he i x).trans hxy).trans (he i y).symm)
    have : DirectedSystem (fun j ↦ G j ⊗[R] H) (fun i j hij ↦ (F i j hij).rTensor H) :=
      inferInstance
    obtain ⟨j, hij, hj⟩ := Module.DirectLimit.of.zero_exact (R := R)
      (f := fun i j hij ↦ (F i j hij).rTensor H)
      ((map_sub _ x y).trans (sub_eq_zero.2 hxy'))
    exact ⟨j, hij, sub_eq_zero.1 ((map_sub _ x y).symm.trans hj)⟩

/-- Let `A` be the filtered colimit of the `R`-algebras `G j`, and let the `G j`-modules `N j` and
the `A`-module `P` be base changes of the `R`-module `H` along maps `p j : H → N j` and
`p' : H → P`.  If additive maps `N i → N j` and `N j → P` are compatible with these maps and
semilinear, then `P` is the filtered colimit of the `N j`. -/
theorem of_linearEquiv_tensor (hf : ∀ j x, f j j le_rfl x = x)
    (hf' : ∀ i j k (h : i ≤ j) (h' : j ≤ k) x, f j k h' (f i j h x) = f i k (h.trans h') x)
    (h : IsStagesColimit (fun i j hij x ↦ f i j hij x) (fun j x ↦ φ j x))
    {N : J → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module (G j) (N j)] {P : Type*}
    [AddCommGroup P] [Module A P] {H : Type*} [AddCommGroup H] [Module R H]
    {p : ∀ j, H → N j} {p' : H → P} (e : ∀ j, G j ⊗[R] H ≃ₗ[G j] N j) (e' : A ⊗[R] H ≃ₗ[A] P)
    (he : ∀ j t x, e j (t ⊗ₜ x) = t • p j x) (he' : ∀ t x, e' (t ⊗ₜ x) = t • p' x)
    (τ : ∀ i j, i ≤ j → N i →+ N j) (π : ∀ j, N j →+ P)
    (hτ : ∀ i j hij t x, τ i j hij (t • p i x) = f i j hij t • p j x)
    (hπ : ∀ j t x, π j (t • p j x) = φ j t • p' x) :
    IsStagesColimit (fun i j hij x ↦ τ i j hij x) (fun j x ↦ π j x) := by
  have h₁ (i j) (hij : i ≤ j) (z : G i ⊗[R] H) :
      e j ((f i j hij).toLinearMap.rTensor H z) = τ i j hij (e i z) := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t x =>
      rw [he, hτ]
      exact he j _ _
  have h₂ (j) (z : G j ⊗[R] H) : e' ((φ j).toLinearMap.rTensor H z) = π j (e j z) := by
    induction z with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t x =>
      rw [he, hπ]
      exact he' _ _
  refine ofEquiv _ _ (fun j ↦ (e j).symm.toEquiv) e'.symm.toEquiv (fun i j hij z ↦ ?_)
    (fun j z ↦ ?_) (h.rTensor H hf hf')
  · exact (e j).symm_apply_eq.2 ((h₁ i j hij _).trans (congrArg _ ((e i).apply_symm_apply z))).symm
  · exact e'.symm_apply_eq.2 ((h₂ j _).trans (congrArg _ ((e j).apply_symm_apply z))).symm

section RingHom

omit [∀ j, Algebra R (G j)] [Algebra R A]

variable {ρ : ∀ j, R →+* G j} {ρ' : R →+* A} {f : ∀ i j, i ≤ j → G i →+* G j} {φ : ∀ j, G j →+* A}

/-- `Stacks.IsStagesColimit.flat` for ring homomorphisms. -/
theorem flat_ringHom (hρ : ∀ i j h x, f i j h (ρ i x) = ρ j x) (hρ' : ∀ j x, φ j (ρ j x) = ρ' x)
    (hf : ∀ j x, f j j le_rfl x = x)
    (hf' : ∀ i j k (h : i ≤ j) (h' : j ≤ k) x, f j k h' (f i j h x) = f i k (h.trans h') x)
    (h : IsStagesColimit (fun i j hij x ↦ f i j hij x) (fun j x ↦ φ j x))
    (hflat : ∀ j, (ρ j).Flat) : ρ'.Flat := by
  let := fun j ↦ (ρ j).toAlgebra
  let := ρ'.toAlgebra
  have : ∀ j, Module.Flat R (G j) := hflat
  exact flat (f := fun i j h ↦ { f i j h with commutes' := hρ i j h })
    (φ := fun j ↦ { φ j with commutes' := hρ' j }) hf hf' h

/-- `Stacks.IsStagesColimit.of_linearEquiv_tensor` for ring homomorphisms. -/
theorem of_exists_linearEquiv_tensor (hρ : ∀ i j h x, f i j h (ρ i x) = ρ j x)
    (hρ' : ∀ j x, φ j (ρ j x) = ρ' x) (hf : ∀ j x, f j j le_rfl x = x)
    (hf' : ∀ i j k (h : i ≤ j) (h' : j ≤ k) x, f j k h' (f i j h x) = f i k (h.trans h') x)
    (h : IsStagesColimit (fun i j hij x ↦ f i j hij x) (fun j x ↦ φ j x))
    {N : J → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module (G j) (N j)] {P : Type*}
    [AddCommGroup P] [Module A P] {H : Type*} [AddCommGroup H] [Module R H]
    {p : ∀ j, H → N j} {p' : H → P}
    (he : ∀ j, letI := (ρ j).toAlgebra
      ∃ e : G j ⊗[R] H ≃ₗ[G j] N j, ∀ t x, e (t ⊗ₜ x) = t • p j x)
    (he' : letI := ρ'.toAlgebra
      ∃ e : A ⊗[R] H ≃ₗ[A] P, ∀ t x, e (t ⊗ₜ x) = t • p' x)
    {τ : ∀ i j, i ≤ j → N i → N j} {π : ∀ j, N j → P}
    (τ_add : ∀ i j h x y, τ i j h (x + y) = τ i j h x + τ i j h y)
    (π_add : ∀ j x y, π j (x + y) = π j x + π j y)
    (hτ : ∀ i j hij t x, τ i j hij (t • p i x) = f i j hij t • p j x)
    (hπ : ∀ j t x, π j (t • p j x) = φ j t • p' x) : IsStagesColimit τ π := by
  let := fun j ↦ (ρ j).toAlgebra
  let := ρ'.toAlgebra
  choose e he using he
  obtain ⟨e', he'⟩ := he'
  exact of_linearEquiv_tensor (f := fun i j h ↦ { f i j h with commutes' := hρ i j h })
    (φ := fun j ↦ { φ j with commutes' := hρ' j }) hf hf' h e e' he he'
    (fun i j h ↦ .mk' (τ i j h) (τ_add i j h)) (fun j ↦ .mk' (π j) (π_add j)) hτ hπ

end RingHom

end Stacks.IsStagesColimit
