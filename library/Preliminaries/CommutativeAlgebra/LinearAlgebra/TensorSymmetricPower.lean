/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialHomotopy
public import Preliminaries.CommutativeAlgebra.ExteriorPower.BaseChange
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseExteriorSymmetricAlgebra
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialQuasiIso
public import Preliminaries.CommutativeAlgebra.TensorAlgebra.SemilinearMap
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraGrading
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification

/-!
# Exterior powers of a tensor product and symmetric powers

Let `R` be a commutative ring and `M`, `N` two `R`-modules. There is a linear map
`⋀ⁿ(M ⊗ N) → ⋀ⁿ M ⊗ Symⁿ N` which sends `(m₁ ⊗ n₁) ∧ ⋯ ∧ (mₙ ⊗ nₙ)` to
`(m₁ ∧ ⋯ ∧ mₙ) ⊗ n₁⋯nₙ`. It is compatible with semilinear maps, and bijective when `N` is free of
rank one.

## Main definitions

* `ExteriorAlgebra.tensorToTensorSymmetric`: the homomorphism of algebras
  `⋀(M ⊗ N) → ⋀ M ⊗ Sym N`.
* `exteriorPower.tensorToTensorSymmetricPower`: the linear map above.

## Main results

* `exteriorPower.tensorToTensorSymmetricPower_ιMulti_tmul`: its values.
* `exteriorPower.span_range_ιMulti_tmul`: the elements `(m₁ ⊗ n₁) ∧ ⋯ ∧ (mₙ ⊗ nₙ)` generate
  `⋀ⁿ(M ⊗ N)`.
* `exteriorPower.bijective_tensorToTensorSymmetricPower`: it is bijective for `N` free of rank one.
-/

@[expose] public section

open scoped TensorProduct

noncomputable section

variable (R : Type*) [CommRing R] (M N : Type*) [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

namespace ExteriorAlgebra

variable {R M N} in
private lemma tensorMap_mul_add_swap (x y : M ⊗[R] N) :
    TensorProduct.map (ι R) (SymmetricAlgebra.ι R N) x *
        TensorProduct.map (ι R) (SymmetricAlgebra.ι R N) y +
      TensorProduct.map (ι R) (SymmetricAlgebra.ι R N) y *
        TensorProduct.map (ι R) (SymmetricAlgebra.ι R N) x = 0 := by
  induction x with
  | add a b ha hb =>
    simp only [map_add, add_mul, mul_add]
    rw [add_add_add_comm, ha, hb, add_zero]
  | tmul m n =>
    induction y with
    | add a b ha hb =>
      simp only [map_add, add_mul, mul_add]
      rw [add_add_add_comm, ha, hb, add_zero]
    | tmul m' n' =>
      simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      rw [mul_comm (SymmetricAlgebra.ι R N n'), ← TensorProduct.add_tmul, ι_add_mul_swap,
        TensorProduct.zero_tmul]

variable {R M N} in
private lemma tensorMap_mul_self (x : M ⊗[R] N) :
    TensorProduct.map (ι R) (SymmetricAlgebra.ι R N) x *
      TensorProduct.map (ι R) (SymmetricAlgebra.ι R N) x = 0 := by
  induction x with
  | add a b ha hb =>
    simp only [map_add, add_mul, mul_add, ha, hb]
    rw [zero_add, add_zero, add_comm]
    exact tensorMap_mul_add_swap a b
  | tmul m n => simp

/-- The homomorphism of algebras `⋀(M ⊗ N) → ⋀ M ⊗ Sym N` extending `m ⊗ n ↦ m ⊗ n`. -/
def tensorToTensorSymmetric :
    ExteriorAlgebra R (M ⊗[R] N) →ₐ[R] ExteriorAlgebra R M ⊗[R] SymmetricAlgebra R N :=
  lift R ⟨TensorProduct.map (ι R) (SymmetricAlgebra.ι R N), by exact tensorMap_mul_self⟩

/-- The homomorphism of algebras `⋀(M ⊗ N) → ⋀ M ⊗ Sym N` restricts on `M ⊗ N` to the tensor product
of the inclusions of `M` in `⋀ M` and of `N` in `Sym N`. -/
@[simp]
theorem tensorToTensorSymmetric_ι (x : M ⊗[R] N) :
    tensorToTensorSymmetric R M N (ι R x) =
      TensorProduct.map (ι R) (SymmetricAlgebra.ι R N) x :=
  lift_ι_apply R _ _ x

/-- The homomorphism `⋀(M ⊗ N) → ⋀ M ⊗ Sym N` sends `(m₁ ⊗ n₁) ∧ ⋯ ∧ (mₙ ⊗ nₙ)` to
`(m₁ ∧ ⋯ ∧ mₙ) ⊗ n₁⋯nₙ`. -/
theorem tensorToTensorSymmetric_ιMulti_tmul {n : ℕ} (m : Fin n → M) (y : Fin n → N) :
    tensorToTensorSymmetric R M N (ιMulti R n fun i ↦ m i ⊗ₜ y i) =
      ιMulti R n m ⊗ₜ ∏ i, SymmetricAlgebra.ι R N (y i) := by
  induction n with
  | zero => simp [ιMulti_zero_apply, Algebra.TensorProduct.one_def]
  | succ n ih =>
    rw [ιMulti_succ_apply, map_mul, tensorToTensorSymmetric_ι, TensorProduct.map_tmul,
      Fin.prod_univ_succ, ιMulti_succ_apply, ← Algebra.TensorProduct.tmul_mul_tmul]
    exact congrArg _ (ih (fun i ↦ m i.succ) fun i ↦ y i.succ)

end ExteriorAlgebra

namespace exteriorPower

/-- The linear map `⋀ⁿ(M ⊗ N) → ⋀ⁿ M ⊗ Symⁿ N` which sends `(m₁ ⊗ n₁) ∧ ⋯ ∧ (mₙ ⊗ nₙ)` to
`(m₁ ∧ ⋯ ∧ mₙ) ⊗ n₁⋯nₙ`. -/
def tensorToTensorSymmetricPower (n : ℕ) :
    ⋀[R]^n (M ⊗[R] N) →ₗ[R] ⋀[R]^n M ⊗[R] SymPow.symmetricPower n R N :=
  TensorProduct.map
      (DirectSum.component R ℕ (fun i ↦ ⋀[R]^i M) n ∘ₗ
        (DirectSum.decomposeLinearEquiv fun i : ℕ ↦ ⋀[R]^i M).toLinearMap)
      (DirectSum.component R ℕ (fun i ↦ SymPow.symmetricPower i R N) n ∘ₗ
        (DirectSum.decomposeLinearEquiv fun i : ℕ ↦ SymPow.symmetricPower i R N).toLinearMap) ∘ₗ
    (ExteriorAlgebra.tensorToTensorSymmetric R M N).toLinearMap ∘ₗ (⋀[R]^n (M ⊗[R] N)).subtype

/-- The map `⋀ⁿ(M ⊗ N) → ⋀ⁿ M ⊗ Symⁿ N` sends `(m₁ ⊗ n₁) ∧ ⋯ ∧ (mₙ ⊗ nₙ)` to
`(m₁ ∧ ⋯ ∧ mₙ) ⊗ n₁⋯nₙ`. -/
theorem tensorToTensorSymmetricPower_ιMulti_tmul {n : ℕ} (m : Fin n → M) (y : Fin n → N) :
    tensorToTensorSymmetricPower R M N n (ιMulti R n fun i ↦ m i ⊗ₜ y i) =
      ιMulti R n m ⊗ₜ ⟨∏ i, SymmetricAlgebra.ι R N (y i), SymmetricAlgebra.prod_ι_mem R y⟩ := by
  have h₁ : DirectSum.decompose (fun i : ℕ ↦ ⋀[R]^i M) (ExteriorAlgebra.ιMulti R n m) =
      DirectSum.of (fun i : ℕ ↦ ⋀[R]^i M) n (ιMulti R n m) :=
    DirectSum.decompose_coe (fun i : ℕ ↦ ⋀[R]^i M) (ιMulti R n m)
  have h₂ := DirectSum.decompose_coe (fun i : ℕ ↦ SymPow.symmetricPower i R N)
    (⟨∏ i, SymmetricAlgebra.ι R N (y i), SymmetricAlgebra.prod_ι_mem R y⟩ :
      SymPow.symmetricPower n R N)
  simp only [tensorToTensorSymmetricPower, LinearMap.comp_apply, Submodule.subtype_apply,
    ιMulti_apply_coe, AlgHom.toLinearMap_apply,
    ExteriorAlgebra.tensorToTensorSymmetric_ιMulti_tmul, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, DirectSum.decomposeLinearEquiv_apply]
  rw [h₁, h₂]
  congr 1 <;> exact DirectSum.of_eq_same _ _

/-- The elements `(m₁ ⊗ n₁) ∧ ⋯ ∧ (mₙ ⊗ nₙ)` generate `⋀ⁿ(M ⊗ N)`. -/
theorem span_range_ιMulti_tmul (n : ℕ) :
    Submodule.span R (Set.range fun x : (Fin n → M) × (Fin n → N) ↦
      ιMulti R n fun i ↦ x.1 i ⊗ₜ[R] x.2 i) = ⊤ := by
  refine eq_top_iff.2 ((ιMulti_span_of_span R n (M ⊗[R] N)
    (TensorProduct.span_tmul_eq_top R M N)).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨a, ha, rfl⟩
  choose m y h using fun i ↦ ha ⟨i, rfl⟩
  exact ⟨(m, y), congrArg _ (funext h)⟩

variable {R M N}

/-- The map `⋀ⁿ(M ⊗ N) → ⋀ⁿ M ⊗ Symⁿ N` is compatible with maps which are semilinear along a
homomorphism `φ : R → S`. The tensor products `M ⊗ N` and `M' ⊗ N'` may be replaced by isomorphic
modules `W` and `W'`, and the targets by modules `V` and `V'` to which they map. -/
theorem map_tensorToTensorSymmetricPower_powMapₛₗ {S : Type*} [CommRing S] {M' N' W W' V V' : Type*}
    [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N'] [AddCommGroup W] [Module R W]
    [AddCommGroup W'] [Module S W'] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module S V']
    {φ : R →+* S} (u : M →ₛₗ[φ] M') (v : N →ₛₗ[φ] N') (p : W ≃ₗ[R] M ⊗[R] N)
    (p' : W' →ₗ[S] M' ⊗[S] N') (w : W →ₛₗ[φ] W')
    (hw : ∀ m y, p' (w (p.symm (m ⊗ₜ y))) = u m ⊗ₜ v y) (n : ℕ)
    (q : ⋀[R]^n M ⊗[R] SymPow.symmetricPower n R N →ₗ[R] V)
    (q' : ⋀[S]^n M' ⊗[S] SymPow.symmetricPower n S N' →ₗ[S] V') (t : V →ₛₗ[φ] V')
    (ht : ∀ x y, t (q (x ⊗ₜ y)) =
      q' (ExteriorAlgebra.powMapₛₗ n φ u x ⊗ₜ SymPow.symMapₛₗ n φ v y))
    (z : ⋀[R]^n W) :
    q' (tensorToTensorSymmetricPower S M' N' n (map n p' (ExteriorAlgebra.powMapₛₗ n φ w z))) =
      t (q (tensorToTensorSymmetricPower R M N n (map n p.toLinearMap z))) := by
  obtain ⟨x, rfl⟩ : ∃ x, map n p.symm.toLinearMap x = z :=
    ⟨map n p.toLinearMap z, by rw [← LinearMap.comp_apply, ← map_comp]; simp⟩
  have hx : x ∈ Submodule.span R _ := (span_range_ιMulti_tmul R M N n).ge Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul r y _ hy => simp only [map_smulₛₗ, hy, RingHom.id_apply]
  | mem y hy =>
    obtain ⟨⟨m, y⟩, rfl⟩ := hy
    simp only [map_apply_ιMulti, ExteriorAlgebra.powMapₛₗ_ιMulti, Function.comp_def,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hw]
    rw [tensorToTensorSymmetricPower_ιMulti_tmul, tensorToTensorSymmetricPower_ιMulti_tmul, ht,
      ExteriorAlgebra.powMapₛₗ_ιMulti]
    congr 2
    exact Subtype.ext (by simp [map_prod])

variable (R N) in
/-- If `N` is free of rank one, `Symⁿ N` is free on the `n`-th power of the generator. -/
private theorem bijective_toSpanSingleton_prod_ι (e : R ≃ₗ[R] N) (n : ℕ) :
    Function.Bijective (LinearMap.toSpanSingleton R (SymPow.symmetricPower n R N)
      ⟨∏ _i : Fin n, SymmetricAlgebra.ι R N (e 1), SymmetricAlgebra.prod_ι_mem R _⟩) := by
  let g : SymPow.symmetricPower n R N :=
    ⟨∏ _i : Fin n, SymmetricAlgebra.ι R N (e 1), SymmetricAlgebra.prod_ι_mem R _⟩
  constructor
  · intro r s hrs
    have h := congrArg (fun z : SymPow.symmetricPower n R N ↦
      SymmetricAlgebra.lift e.symm.toLinearMap (z : SymmetricAlgebra R N)) hrs
    simpa [g] using h
  · rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro ⟨z, hz⟩ -
    have hz' := hz
    rw [SymmetricAlgebra.symmetricPower_eq_span_prod_ι] at hz'
    suffices h : z ∈ Submodule.map (SymPow.symmetricPower n R N).subtype
        (LinearMap.range (LinearMap.toSpanSingleton R _ g)) by
      obtain ⟨z', hz'', rfl⟩ := h
      exact hz''
    refine Submodule.span_le.2 ?_ hz'
    rintro _ ⟨s, rfl⟩
    refine ⟨_, ⟨∏ i, e.symm (s i), rfl⟩, ?_⟩
    have h (i : Fin n) : SymmetricAlgebra.ι R N (s i) =
        e.symm (s i) • SymmetricAlgebra.ι R N (e 1) := by
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
    simp only [h, Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
    exact Algebra.smul_def _ _

/-- If `N` is free of rank one, `⋀ⁿ(M ⊗ N) → ⋀ⁿ M ⊗ Symⁿ N` is bijective. -/
theorem bijective_tensorToTensorSymmetricPower (e : R ≃ₗ[R] N) (n : ℕ) :
    Function.Bijective (tensorToTensorSymmetricPower R M N n) := by
  -- `Symⁿ N` is free on the `n`-th power of the generator.
  let g : SymPow.symmetricPower n R N :=
    ⟨∏ _i : Fin n, SymmetricAlgebra.ι R N (e 1), SymmetricAlgebra.prod_ι_mem R _⟩
  have hg : Function.Bijective (LinearMap.toSpanSingleton R _ g) :=
    bijective_toSpanSingleton_prod_ι R N e n
  let i : M ≃ₗ[R] M ⊗[R] N :=
    (TensorProduct.rid R M).symm ≪≫ₗ TensorProduct.congr (LinearEquiv.refl R M) e
  have hi (m : M) : i m = m ⊗ₜ e 1 := by simp [i]
  have key : tensorToTensorSymmetricPower R M N n ∘ₗ map n i.toLinearMap =
      (TensorProduct.congr (LinearEquiv.refl R _) (LinearEquiv.ofBijective _ hg)).toLinearMap ∘ₗ
        (TensorProduct.rid R (⋀[R]^n M)).symm.toLinearMap := by
    refine linearMap_ext (AlternatingMap.ext fun m ↦ ?_)
    have h := tensorToTensorSymmetricPower_ιMulti_tmul R M N m fun _ ↦ e 1
    simp only [← hi] at h
    simpa [g, map_apply_ιMulti, Function.comp_def] using h
  refine (Function.Bijective.of_comp_iff _ (g := map n i.toLinearMap) (mapEquiv i n).bijective).1 ?_
  rw [← LinearMap.coe_comp, key, LinearMap.coe_comp]
  exact (LinearEquiv.bijective _).comp (LinearEquiv.bijective _)

end exteriorPower
