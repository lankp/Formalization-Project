/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/SymmetricPower/Presentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Presentations of symmetric and exterior powers

## Main definitions

* `SymPow.symmetricPower`: the `n`-th symmetric power, as a submodule of the symmetric algebra.
* `SymPow.symAlgMap`: the map of symmetric algebras induced by a linear map.
* `ExtPow.beta`: the map `M₂ ⊗ ⋀ᵏ(M₁) → ⋀ᵏ⁺¹(M₁)` induced by `g : M₂ → M₁`.

## Main results

* `exterior_power_presentation`: for an exact sequence `M₂ → M₁ → M → 0`, the sequence
  `M₂ ⊗ ⋀ᵏ(M₁) → ⋀ᵏ⁺¹(M₁) → ⋀ᵏ⁺¹(M) → 0` is exact.
-/

@[expose] public section

open scoped TensorProduct

/-! ## Symmetric powers -/

namespace SymPow

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The homomorphism of symmetric algebras induced by `f : M →ₗ[R] N`. See also [EGA, II 1.7.1],
[EGA, II 1.7.2], [EGA, II 4.1.2], [EGA, II 2.9.5]. -/
noncomputable def symAlgMap (f : M →ₗ[R] N) :
    SymmetricAlgebra R M →ₐ[R] SymmetricAlgebra R N :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι R N).comp f)

/-- The map `symAlgMap f` sends `ι m` to `ι (f m)`. See also [EGA, II 1.7.1], [EGA, II 2.9.5]. -/
theorem symAlgMap_ι (f : M →ₗ[R] N) (m : M) :
    symAlgMap f (SymmetricAlgebra.ι R M m) = SymmetricAlgebra.ι R N (f m) := by
  simp [symAlgMap, SymmetricAlgebra.lift_ι_apply]

/-- The `n`-th symmetric power of `M`: the part of degree `n` of the symmetric algebra. See also
[SGA, 3 VIIB 1.2.4]. -/
@[ega "II 1.7.1", sga "3 VIIA 4.3.3", sga "6 II AppII.1.2.4"]
abbrev symmetricPower (n : ℕ) (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Submodule R (SymmetricAlgebra R M) :=
  (LinearMap.range (SymmetricAlgebra.ι R M)) ^ n

variable {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

/-- The product of `ι m` with an element of degree `k` has degree `k + 1`. -/
theorem mul_mem_succ (k : ℕ) (m : M₁) (y : symmetricPower k R M₁) :
    SymmetricAlgebra.ι R M₁ m * (y : SymmetricAlgebra R M₁) ∈ symmetricPower (k+1) R M₁ := by
  unfold symmetricPower
  rw [pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ m) y.property

end SymPow

/-- If `a ∈ S` whenever `p` holds, then `if p then a else 0` lies in `S`. -/
private theorem ite_zero_mem {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    (S : Submodule R A) {p : Prop} [Decidable p] {a : A} (h : p → a ∈ S) :
    (if p then a else 0) ∈ S :=
  ite_mem.2 ⟨h, fun _ ↦ S.zero_mem⟩

/-! ### The degree map and the section map for symmetric algebras -/

namespace SymPow

section

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

open Polynomial

/-- The degree-tracking linear map `m ↦ C(ι m) * X`. -/
noncomputable def degreeMapLin : M →ₗ[R] Polynomial (SymmetricAlgebra R M) :=
  (LinearMap.mulRight R (Polynomial.X : Polynomial (SymmetricAlgebra R M))).comp
    ((Polynomial.CAlgHom.toLinearMap).comp (SymmetricAlgebra.ι R M))

/-- The degree-tracking algebra map `degreeMap : Sym(M) → Sym(M)[X]`, `ι m ↦ C(ι m)·X`.
On a degree-`d` element `w`, `degreeMap w = C w · X^d`. -/
noncomputable def degreeMap : SymmetricAlgebra R M →ₐ[R] Polynomial (SymmetricAlgebra R M) :=
  SymmetricAlgebra.lift degreeMapLin

/-- `degreeMap` sends a degree-`1` generator `ι m` to `C (ι m) * X`. -/
theorem degreeMap_ι (m : M) : degreeMap (SymmetricAlgebra.ι R M m)
    = Polynomial.C (SymmetricAlgebra.ι R M m) * Polynomial.X := by
  rw [degreeMap, SymmetricAlgebra.lift_ι_apply, degreeMapLin, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
    Polynomial.CAlgHom_apply]

/-- On degree-`d` elements, `degreeMap w = C w · X^d`. -/
theorem degreeMap_eq_of_mem (d : ℕ) (w : SymmetricAlgebra R M) (hw : w ∈ symmetricPower d R M) :
    degreeMap w = Polynomial.C w * Polynomial.X ^ d := by
  induction d generalizing w with
  | zero =>
    rw [symmetricPower, pow_zero, Submodule.mem_one] at hw
    obtain ⟨r, rfl⟩ := hw
    simp
  | succ n ih =>
    rw [symmetricPower, pow_succ'] at hw
    refine Submodule.mul_induction_on hw ?_ ?_
    · rintro _ ⟨x, rfl⟩ b hb
      rw [map_mul, degreeMap_ι, ih b hb, Polynomial.C_mul, pow_succ]
      ring
    · intro x y hx hy
      rw [map_add, hx, hy, map_add, add_mul]

/-- The symmetric algebra is generated as an `R`-algebra by the image of `ι`. -/
theorem adjoin_range_ι :
    Algebra.adjoin R (Set.range (SymmetricAlgebra.ι R M)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | ι m => exact Algebra.subset_adjoin ⟨m, rfl⟩
  | mul a b ha hb => exact mul_mem ha hb
  | add a b ha hb => exact add_mem ha hb

/-- The degree-`i` coefficient of `degreeMap a` lies in `Sym^i`. -/
theorem coeff_degreeMap_mem (a : SymmetricAlgebra R M) (i : ℕ) :
    (degreeMap a).coeff i ∈ symmetricPower i R M := by
  have hmem : a ∈ Algebra.adjoin R (Set.range (SymmetricAlgebra.ι R M)) := by
    rw [adjoin_range_ι]; trivial
  induction hmem using Algebra.adjoin_induction generalizing i with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    rw [degreeMap_ι, Polynomial.coeff_C_mul_X]
    refine ite_zero_mem _ fun h ↦ ?_
    rw [h, symmetricPower, pow_one]; exact ⟨m, rfl⟩
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    refine ite_zero_mem _ fun h ↦ ?_
    rw [h, symmetricPower, pow_zero, Submodule.mem_one]
    exact ⟨r, rfl⟩
  | add x y hx hy ihx ihy =>
    rw [map_add, Polynomial.coeff_add]
    exact Submodule.add_mem _ (ihx i) (ihy i)
  | mul x y hx hy ihx ihy =>
    rw [map_mul, Polynomial.coeff_mul]
    apply Submodule.sum_mem
    rintro ⟨p, q⟩ hpq
    replace hpq := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    rw [← hpq, symmetricPower, pow_add]
    exact Submodule.mul_mem_mul (ihx p) (ihy q)

variable {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

/-- The ideal of `Sym(M₁)` generated by `ι(range g)`. -/
noncomputable def rangeIdeal (g : M₂ →ₗ[R] M₁) : Ideal (SymmetricAlgebra R M₁) :=
  Ideal.span (Set.range (fun a : M₂ ↦ SymmetricAlgebra.ι R M₁ (g a)))

/-- `ι v` lies in the ideal `rangeIdeal g` whenever `v` is in the range of `g`. -/
theorem ι_mem_rangeIdeal (g : M₂ →ₗ[R] M₁) {v : M₁} (hv : v ∈ LinearMap.range g) :
    SymmetricAlgebra.ι R M₁ v ∈ rangeIdeal g := by
  obtain ⟨a, rfl⟩ := hv; exact Ideal.subset_span ⟨a, rfl⟩

/-- The degree-`1` submodule `ι (g M₂)`. -/
noncomputable abbrev rangeSubmodule (g : M₂ →ₗ[R] M₁) : Submodule R (SymmetricAlgebra R M₁) :=
  LinearMap.range ((SymmetricAlgebra.ι R M₁).comp g)

/-- Multiplying `P * Sym^e` by `Sym^p` gives `P * Sym^{p+e}`, for any submodule `P`. -/
theorem sym_mul_le (P : Submodule R (SymmetricAlgebra R M₁)) (p e : ℕ) :
    symmetricPower p R M₁ * (P * symmetricPower e R M₁) =
      P * symmetricPower (p+e) R M₁ := by
  rw [mul_left_comm, ← pow_add]

/-- The graded decomposition of ideal elements: an element of `I` has no degree-`0` part, and its
degree-`(d+1)` part lies in `rangeSubmodule * Sym^d`. -/
theorem rangeIdeal_degree (g : M₂ →ₗ[R] M₁) {z : SymmetricAlgebra R M₁} (hz : z ∈ rangeIdeal g) :
    (degreeMap z).coeff 0 = 0 ∧
      ∀ d : ℕ, (degreeMap z).coeff (d+1) ∈ rangeSubmodule g * symmetricPower d R M₁ := by
  rw [rangeIdeal] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [degreeMap_ι]
    refine ⟨by simp, fun d ↦ ?_⟩
    rw [Polynomial.coeff_C_mul_X]
    refine ite_zero_mem _ fun h ↦ ?_
    obtain rfl := Nat.succ.inj h
    rw [symmetricPower, pow_zero, Submodule.mul_one]
    exact LinearMap.mem_range_self _ a
  | zero => simp
  | add x y hx hy ihx ihy =>
    refine ⟨by rw [map_add, Polynomial.coeff_add, ihx.1, ihy.1, add_zero], fun d ↦ ?_⟩
    rw [map_add degreeMap, Polynomial.coeff_add]
    exact Submodule.add_mem _ (ihx.2 d) (ihy.2 d)
  | smul a x hx ih =>
    rw [smul_eq_mul, map_mul]
    refine ⟨by rw [Polynomial.mul_coeff_zero, ih.left, mul_zero], fun d ↦ ?_⟩
    rw [Polynomial.coeff_mul]
    refine Submodule.sum_mem _ fun ⟨p, q⟩ hpq ↦ ?_
    replace hpq := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    rcases q with _ | e
    · rw [ih.left, mul_zero]
      exact Submodule.zero_mem _
    · rw [← show p + e = d by lia]
      exact (sym_mul_le (rangeSubmodule g) p e).le
        (Submodule.mul_mem_mul (coeff_degreeMap_mem a p) (ih.right e))

end

section

variable {R M M₁ M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- Two lifts of the same element have equal `ι`-image mod `I` when `ker f ≤ range g`. -/
theorem mk_ι_eq (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hexact : LinearMap.ker f ≤ LinearMap.range g) {u v : M₁} (huv : f u = f v) :
    Ideal.Quotient.mk (rangeIdeal g) (SymmetricAlgebra.ι R M₁ u)
      = Ideal.Quotient.mk (rangeIdeal g) (SymmetricAlgebra.ι R M₁ v) := by
  rw [Ideal.Quotient.eq, ← map_sub]; apply ι_mem_rangeIdeal
  apply hexact
  rw [LinearMap.mem_ker, map_sub, huv, sub_self]

/-- The quotient map `Sym(M₁) → Sym(M₁)/I` is `R`-linear. -/
theorem mk_smul (g : M₂ →ₗ[R] M₁) (c : R) (x : SymmetricAlgebra R M₁) :
    c • Ideal.Quotient.mk (rangeIdeal g) x = Ideal.Quotient.mk (rangeIdeal g) (c • x) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R, map_smul]

/-- The well-defined linear "section" `M → Sym(M₁)/I` (via a set-theoretic section of `f`). -/
noncomputable def phiMap (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) :
    M →ₗ[R] (SymmetricAlgebra R M₁ ⧸ rangeIdeal g) where
  toFun m := Ideal.Quotient.mk (rangeIdeal g) (SymmetricAlgebra.ι R M₁ (Function.surjInv hf m))
  map_add' a b := by
    have hf' : ∀ x, f (Function.surjInv hf x) = x := Function.rightInverse_surjInv hf
    rw [← map_add, ← map_add]; exact mk_ι_eq g f hexact (by rw [hf', map_add, hf', hf'])
  map_smul' c a := by
    simp only [RingHom.id_apply]
    have hf' : ∀ x, f (Function.surjInv hf x) = x := Function.rightInverse_surjInv hf
    rw [mk_smul, ← map_smul]; exact mk_ι_eq g f hexact (by rw [hf', map_smul, hf'])

/-- `phiMap` sends `m` to the class of `ι (surjInv f m)` in `Sym(M₁)/I`. -/
theorem phiMap_apply (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) (m : M) :
    phiMap g f hf hexact m
      = Ideal.Quotient.mk (rangeIdeal g) (SymmetricAlgebra.ι R M₁ (Function.surjInv hf m)) := rfl

/-- The section algebra map `Ψ : Sym(M) → Sym(M₁)/I`. -/
noncomputable def sectionAlgHom (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) :
    SymmetricAlgebra R M →ₐ[R] (SymmetricAlgebra R M₁ ⧸ rangeIdeal g) :=
  SymmetricAlgebra.lift (phiMap g f hf hexact)

/-- `Ψ` sends a degree-`1` generator `ι m` to `phiMap m`. -/
theorem sectionAlgHom_ι (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) (m : M) :
    sectionAlgHom g f hf hexact (SymmetricAlgebra.ι R M m) = phiMap g f hf hexact m := by
  unfold sectionAlgHom; rw [SymmetricAlgebra.lift_ι_apply]

/-- The composite `Ψ ∘ (symAlgMap f)` is the quotient map `Sym(M₁) → Sym(M₁)/I`. -/
theorem sectionAlgHom_comp (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) :
    (sectionAlgHom g f hf hexact).comp (symAlgMap f) = Ideal.Quotient.mkₐ R (rangeIdeal g) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.coe_ofClass, AlgHom.comp_apply, symAlgMap_ι,
    sectionAlgHom_ι, phiMap_apply, Ideal.Quotient.mkₐ_eq_mk]
  exact mk_ι_eq g f hexact (Function.rightInverse_surjInv hf (f x))

/-- The kernel of `symAlgMap f` is contained in `I`. -/
theorem ker_symAlgMap_le_rangeIdeal (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g)
    {z : SymmetricAlgebra R M₁} (hz : symAlgMap f z = 0) : z ∈ rangeIdeal g := by
  have h := congrArg (fun φ ↦ φ z) (sectionAlgHom_comp g f hf hexact)
  simp only [AlgHom.comp_apply] at h
  rw [hz, map_zero, Ideal.Quotient.mkₐ_eq_mk] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact h.symm

end

end SymPow

/-! ## Exterior powers -/

namespace ExtPow

variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]

/-- The product of `ι m` with an element of degree `k` has degree `k + 1`. -/
theorem wedge_mem_succ (k : ℕ) (m : M₁) (y : ⋀[R]^k M₁) :
    ExteriorAlgebra.ι R m * (y : ExteriorAlgebra R M₁) ∈ ⋀[R]^(k+1) M₁ := by
  rw [ExteriorAlgebra.exteriorPower, pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ m) y.property

/-- The bilinear map `(m₂, y) ↦ ι (g m₂) ∧ y`. -/
noncomputable def betaBil (k : ℕ) (g : M₂ →ₗ[R] M₁) :
    M₂ →ₗ[R] (⋀[R]^k M₁) →ₗ[R] (⋀[R]^(k+1) M₁) where
  toFun m₂ :=
    { toFun := fun y ↦ ⟨ExteriorAlgebra.ι R (g m₂) * (y : ExteriorAlgebra R M₁),
        wedge_mem_succ k (g m₂) y⟩
      map_add' := by intro y z; ext; simp [mul_add]
      map_smul' := by intro c y; ext; simp }
  map_add' := by intro a b; ext y; simp [map_add, add_mul]
  map_smul' := by intro c a; ext y; simp [map_smul]

/-- The map `M₂ ⊗ ⋀ᵏ(M₁) → ⋀ᵏ⁺¹(M₁)`, `m₂ ⊗ y ↦ g m₂ ∧ y`. -/
noncomputable def beta (k : ℕ) (g : M₂ →ₗ[R] M₁) :
    M₂ ⊗[R] (⋀[R]^k M₁) →ₗ[R] (⋀[R]^(k+1) M₁) :=
  TensorProduct.lift (betaBil k g)

/-- `β(m₂ ⊗ (y₁∧⋯∧y_k)) = g(m₂)∧y₁∧⋯∧y_k`. -/
theorem beta_tmul (k : ℕ) (g : M₂ →ₗ[R] M₁) (m₂ : M₂) (y : ⋀[R]^k M₁) :
    (beta k g (m₂ ⊗ₜ y) : ExteriorAlgebra R M₁)
      = ExteriorAlgebra.ι R (g m₂) * (y : ExteriorAlgebra R M₁) := rfl

end ExtPow

/-! ## Main statements -/

open SymPow ExtPow

/-! ### Exterior powers -/

/-! ### The degree map and the section map for exterior algebras -/

namespace ExtPow

open Polynomial

section DegreeMap
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The degree-tracking linear map `m ↦ C(ι m) * X`. -/
noncomputable def degreeMapLin : M →ₗ[R] Polynomial (ExteriorAlgebra R M) :=
  (LinearMap.mulRight R (Polynomial.X : Polynomial (ExteriorAlgebra R M))).comp
    ((Polynomial.CAlgHom.toLinearMap).comp (ExteriorAlgebra.ι R))

/-- The linear map `degreeMapLin` has square zero, so it factors through the exterior algebra. -/
theorem degreeMapLin_mul_self (m : M) :
    degreeMapLin (R := R) (M := M) m * degreeMapLin (R := R) (M := M) m = 0 := by
  simp only [degreeMapLin, LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply,
    Polynomial.CAlgHom_apply]
  rw [mul_assoc, ← mul_assoc Polynomial.X, Polynomial.X_mul, mul_assoc, ← pow_two, ← mul_assoc,
    ← Polynomial.C_mul, ExteriorAlgebra.ι_sq_zero, map_zero, zero_mul]

/-- The degree-tracking algebra map `degreeMap : ∧(M) → ∧(M)[X]`, `ι m ↦ C(ι m)·X`.
On a degree-`d` element `w`, `degreeMap w = C w · X^d`. -/
noncomputable def degreeMap : ExteriorAlgebra R M →ₐ[R] Polynomial (ExteriorAlgebra R M) :=
  ExteriorAlgebra.lift R ⟨degreeMapLin, degreeMapLin_mul_self⟩

/-- `degreeMap` sends a degree-`1` generator `ι m` to `C (ι m) * X`. -/
theorem degreeMap_ι (m : M) : degreeMap (ExteriorAlgebra.ι R m)
    = Polynomial.C (ExteriorAlgebra.ι R m) * Polynomial.X := by
  unfold degreeMap
  rw [ExteriorAlgebra.lift_ι_apply]
  rw [degreeMapLin, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply, Polynomial.CAlgHom_apply]

/-- On degree-`d` elements, `degreeMap w = C w · X^d`. -/
theorem degreeMap_eq_of_mem (d : ℕ) (w : ExteriorAlgebra R M) (hw : w ∈ ⋀[R]^d M) :
    degreeMap w = Polynomial.C w * Polynomial.X ^ d := by
  induction d generalizing w with
  | zero =>
    rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.mem_one] at hw
    obtain ⟨r, rfl⟩ := hw
    simp
  | succ n ih =>
    rw [ExteriorAlgebra.exteriorPower, pow_succ'] at hw
    refine Submodule.mul_induction_on hw ?_ ?_
    · rintro a ⟨m, rfl⟩ b hb
      have hcb : Polynomial.X * Polynomial.C b = Polynomial.C b * Polynomial.X :=
        (Polynomial.commute_X (Polynomial.C b)).eq
      have hxn : Polynomial.X * Polynomial.X ^ n = Polynomial.X ^ n * Polynomial.X :=
        ((Commute.refl (Polynomial.X : Polynomial (ExteriorAlgebra R M))).pow_right n).eq
      rw [map_mul, degreeMap_ι, ih b hb, Polynomial.C_mul, pow_succ,
        mul_assoc, ← mul_assoc Polynomial.X, hcb, mul_assoc (Polynomial.C b), hxn,
        ← mul_assoc, ← mul_assoc]
    · intro x y hx hy
      rw [map_add, hx, hy, map_add, add_mul]

/-- The degree-`i` coefficient of `degreeMap a` lies in `∧^i`. -/
theorem coeff_degreeMap_mem (a : ExteriorAlgebra R M) (i : ℕ) :
    (degreeMap a).coeff i ∈ ⋀[R]^i M := by
  have hmem : a ∈ Algebra.adjoin R (Set.range (ExteriorAlgebra.ι R (M := M))) := by
    rw [CliffordAlgebra.adjoin_range_ι]; trivial
  induction hmem using Algebra.adjoin_induction generalizing i with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    rw [degreeMap_ι, Polynomial.coeff_C_mul_X]
    refine ite_zero_mem _ fun h ↦ ?_
    rw [h, ExteriorAlgebra.exteriorPower, pow_one]
    exact LinearMap.mem_range_self _ m
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    refine ite_zero_mem _ fun h ↦ ?_
    rw [h, ExteriorAlgebra.exteriorPower, pow_zero, Submodule.mem_one]
    exact ⟨r, rfl⟩
  | add x y hx hy ihx ihy =>
    rw [map_add, Polynomial.coeff_add]
    exact Submodule.add_mem _ (ihx i) (ihy i)
  | mul x y hx hy ihx ihy =>
    rw [map_mul, Polynomial.coeff_mul]
    apply Submodule.sum_mem
    rintro ⟨p, q⟩ hpq
    replace hpq := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    rw [← hpq, ExteriorAlgebra.exteriorPower, pow_add]
    exact Submodule.mul_mem_mul (ihx p) (ihy q)

end DegreeMap

section Ideal
variable {R : Type*} [CommRing R]
variable {M M₁ M₂ : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- The two-sided ideal of `∧(M₁)` generated by `ι(range g)`. -/
noncomputable def rangeIdeal (g : M₂ →ₗ[R] M₁) : TwoSidedIdeal (ExteriorAlgebra R M₁) :=
  TwoSidedIdeal.span (Set.range (fun a : M₂ ↦ ExteriorAlgebra.ι R (g a)))

/-- The quotient ring `∧(M₁) / rangeIdeal g`. -/
abbrev RangeIdealQuot (g : M₂ →ₗ[R] M₁) : Type _ := (rangeIdeal g).ringCon.Quotient

/-- The quotient algebra map. -/
noncomputable def mkA (g : M₂ →ₗ[R] M₁) : ExteriorAlgebra R M₁ →ₐ[R] RangeIdealQuot g :=
  { (rangeIdeal g).ringCon.mk' with commutes' := fun _ ↦ rfl }

/-- `mkA g` is the quotient map of the two-sided ideal `rangeIdeal g`. -/
theorem mkA_apply (g : M₂ →ₗ[R] M₁) (x : ExteriorAlgebra R M₁) :
    mkA g x = (rangeIdeal g).ringCon.mk' x := rfl

/-- `ι v` lies in the ideal `rangeIdeal g` whenever `v` is in the range of `g`. -/
theorem ι_mem_rangeIdeal (g : M₂ →ₗ[R] M₁) {v : M₁} (hv : v ∈ LinearMap.range g) :
    ExteriorAlgebra.ι R v ∈ rangeIdeal g := by
  obtain ⟨a, rfl⟩ := hv; exact TwoSidedIdeal.subset_span ⟨a, rfl⟩

/-- An element dies in the quotient by `rangeIdeal g` if and only if it lies in `rangeIdeal g`. -/
theorem mkA_eq_zero_iff (g : M₂ →ₗ[R] M₁) (x : ExteriorAlgebra R M₁) :
    mkA g x = 0 ↔ x ∈ rangeIdeal g := by
  rw [mkA_apply, TwoSidedIdeal.mem_iff]
  constructor
  · intro h; have := (rangeIdeal g).ringCon.eq.mp h; simpa using this
  · intro h; exact (rangeIdeal g).ringCon.eq.mpr (by simpa using h)

/-- Two lifts of the same element have equal `ι`-image mod `I` when `ker f ≤ range g`. -/
theorem mk_ι_eq (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hexact : LinearMap.ker f ≤ LinearMap.range g) {u v : M₁} (huv : f u = f v) :
    mkA g (ExteriorAlgebra.ι R u) = mkA g (ExteriorAlgebra.ι R v) := by
  rw [← sub_eq_zero, ← map_sub, mkA_eq_zero_iff, ← map_sub]
  apply ι_mem_rangeIdeal
  apply hexact
  rw [LinearMap.mem_ker, map_sub, huv, sub_self]

/-- The well-defined linear "section" `M → ∧(M₁)/I` (via a set-theoretic section of `f`). -/
noncomputable def phiMap (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) :
    M →ₗ[R] RangeIdealQuot g where
  toFun m := mkA g (ExteriorAlgebra.ι R (Function.surjInv hf m))
  map_add' a b := by
    have hf' : ∀ x, f (Function.surjInv hf x) = x := Function.rightInverse_surjInv hf
    rw [← map_add, ← map_add]; exact mk_ι_eq g f hexact (by rw [hf', map_add, hf', hf'])
  map_smul' c a := by
    simp only [RingHom.id_apply, ← map_smul]
    have hf' : ∀ x, f (Function.surjInv hf x) = x := Function.rightInverse_surjInv hf
    exact mk_ι_eq g f hexact (by rw [hf', map_smul, hf'])

/-- `phiMap` sends `m` to the class of `ι (surjInv f m)` in `∧(M₁)/I`. -/
theorem phiMap_apply (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) (m : M) :
    phiMap g f hf hexact m = mkA g (ExteriorAlgebra.ι R (Function.surjInv hf m)) := rfl

/-- The image of `phiMap` consists of square-zero elements. -/
theorem phiMap_sq (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) (m : M) :
    phiMap g f hf hexact m * phiMap g f hf hexact m = 0 := by
  rw [phiMap_apply, ← map_mul, ExteriorAlgebra.ι_sq_zero, map_zero]

/-- The section algebra map `Ψ : ∧(M) → ∧(M₁)/I`. -/
noncomputable def sectionAlgHom (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) :
    ExteriorAlgebra R M →ₐ[R] RangeIdealQuot g :=
  ExteriorAlgebra.lift R ⟨phiMap g f hf hexact, phiMap_sq g f hf hexact⟩

/-- `Ψ` sends a degree-`1` generator `ι m` to `phiMap m`. -/
theorem sectionAlgHom_ι (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) (m : M) :
    sectionAlgHom g f hf hexact (ExteriorAlgebra.ι R m) = phiMap g f hf hexact m := by
  unfold sectionAlgHom; rw [ExteriorAlgebra.lift_ι_apply]

/-- The composite `Ψ ∘ (ExteriorAlgebra.map f)` is the quotient map `∧(M₁) → ∧(M₁)/I`. -/
theorem sectionAlgHom_comp (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g) :
    (sectionAlgHom g f hf hexact).comp (ExteriorAlgebra.map f) = mkA g := by
  apply ExteriorAlgebra.hom_ext
  ext x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, AlgHom.comp_apply]
  rw [ExteriorAlgebra.map_apply_ι, sectionAlgHom_ι, phiMap_apply]
  exact mk_ι_eq g f hexact (Function.rightInverse_surjInv hf (f x))

/-- The kernel of `ExteriorAlgebra.map f` is contained in `I`. -/
theorem ker_extMap_le_rangeIdeal (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g)
    {z : ExteriorAlgebra R M₁} (hz : ExteriorAlgebra.map f z = 0) : z ∈ rangeIdeal g := by
  have h := congrArg (fun φ ↦ φ z) (sectionAlgHom_comp g f hf hexact)
  simp only [AlgHom.comp_apply] at h
  rw [hz, map_zero] at h
  rw [← mkA_eq_zero_iff]
  exact h.symm

end Ideal

section Degree
variable {R : Type*} [CommRing R]
variable {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- The degree-`1` submodule `ι (g M₂)`. -/
noncomputable abbrev rangeSubmodule (g : M₂ →ₗ[R] M₁) : Submodule R (ExteriorAlgebra R M₁) :=
  LinearMap.range ((ExteriorAlgebra.ι R (M := M₁)).comp g)

local notation "𝕀" => (LinearMap.range (ExteriorAlgebra.ι R (M := M₁)))

/-- The image of `beta k g` in the exterior algebra is `rangeSubmodule g * ⋀ᵏ`. -/
theorem range_beta_map (k : ℕ) (g : M₂ →ₗ[R] M₁) :
    (LinearMap.range (beta k g)).map (⋀[R]^(k+1) M₁).subtype
      = rangeSubmodule g * ⋀[R]^k M₁ := by
  apply le_antisymm
  · rintro _ ⟨w, ⟨t, rfl⟩, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul m₂ y =>
      rw [Submodule.subtype_apply, beta_tmul]
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self (ExteriorAlgebra.ι R ∘ₗ g) m₂)
        y.property
    | add a b ha hb =>
      rw [map_add]; exact Submodule.add_mem _ ha hb
  · rw [Submodule.mul_le]
    rintro _ ⟨m₂, rfl⟩ y hy
    refine Submodule.mem_map.2 ⟨beta k g (m₂ ⊗ₜ ⟨y, hy⟩), LinearMap.mem_range_self _ _, ?_⟩
    rw [Submodule.subtype_apply, beta_tmul, LinearMap.comp_apply]

/-- `range ι * rangeSubmodule ≤ rangeSubmodule * range ι` (anticommutation of degree-1
elements). -/
theorem range_ι_mul_rangeSubmodule_le (g : M₂ →ₗ[R] M₁) :
    𝕀 * rangeSubmodule g ≤ rangeSubmodule g * 𝕀 := by
  rw [Submodule.mul_le]
  rintro _ ⟨a, rfl⟩ _ ⟨m₂, rfl⟩
  rw [LinearMap.comp_apply, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a (g m₂))]
  exact Submodule.neg_mem _ (Submodule.mul_mem_mul
    (LinearMap.mem_range_self (ExteriorAlgebra.ι R ∘ₗ g) m₂) (LinearMap.mem_range_self _ a))

/-- `range ι ^ p * rangeSubmodule ≤ rangeSubmodule * range ι ^ p`. -/
theorem pow_range_ι_mul_rangeSubmodule_le (g : M₂ →ₗ[R] M₁) (p : ℕ) :
    𝕀 ^ p * rangeSubmodule g ≤ rangeSubmodule g * 𝕀 ^ p := by
  induction p with
  | zero => simp
  | succ n ih =>
    have step1 : 𝕀 ^ (n+1) * rangeSubmodule g = 𝕀 * (𝕀 ^ n * rangeSubmodule g) := by
      rw [pow_succ', mul_assoc]
    have step2 : rangeSubmodule g * 𝕀 ^ (n+1) = (rangeSubmodule g * 𝕀) * 𝕀 ^ n := by
      rw [pow_succ', mul_assoc]
    rw [step1, step2]
    calc 𝕀 * (𝕀 ^ n * rangeSubmodule g) ≤ 𝕀 * (rangeSubmodule g * 𝕀 ^ n) := mul_le_mul_right ih _
      _ = (𝕀 * rangeSubmodule g) * 𝕀 ^ n := by rw [mul_assoc]
      _ ≤ (rangeSubmodule g * 𝕀) * 𝕀 ^ n := mul_le_mul_left (range_ι_mul_rangeSubmodule_le g) _

/-- Left multiplication: `∧^p * (rangeSubmodule * ∧^e) ≤ rangeSubmodule * ∧^(p+e)`. -/
theorem ext_mul_le_left (g : M₂ →ₗ[R] M₁) (p e : ℕ) :
    𝕀 ^ p * (rangeSubmodule g * 𝕀 ^ e) ≤ rangeSubmodule g * 𝕀 ^ (p + e) := by
  have step1 : 𝕀 ^ p * (rangeSubmodule g * 𝕀 ^ e) = (𝕀 ^ p * rangeSubmodule g) * 𝕀 ^ e := by
    rw [mul_assoc]
  have step2 : rangeSubmodule g * 𝕀 ^ (p+e) = (rangeSubmodule g * 𝕀 ^ p) * 𝕀 ^ e := by
    rw [pow_add, mul_assoc]
  rw [step1, step2]
  exact mul_le_mul_left (pow_range_ι_mul_rangeSubmodule_le g p) _

/-- Right multiplication: `(rangeSubmodule * ∧^e) * ∧^q ≤ rangeSubmodule * ∧^(e+q)`. -/
theorem ext_mul_le_right (g : M₂ →ₗ[R] M₁) (e q : ℕ) :
    (rangeSubmodule g * 𝕀 ^ e) * 𝕀 ^ q ≤ rangeSubmodule g * 𝕀 ^ (e + q) := by
  rw [mul_assoc, ← pow_add]

/-- If `z` has no degree-`0` part and its degree-`(d+1)` part lies in `rangeSubmodule * ∧^d`, then
the same holds for `a * z`. -/
private theorem degree_mul_left (g : M₂ →ₗ[R] M₁) (a : ExteriorAlgebra R M₁)
    {z : ExteriorAlgebra R M₁} (hz : (degreeMap z).coeff 0 = 0 ∧
      ∀ d : ℕ, (degreeMap z).coeff (d + 1) ∈ rangeSubmodule g * ⋀[R]^d M₁) :
    (degreeMap (a * z)).coeff 0 = 0 ∧
      ∀ d : ℕ, (degreeMap (a * z)).coeff (d + 1) ∈ rangeSubmodule g * ⋀[R]^d M₁ := by
  rw [map_mul]
  refine ⟨by rw [Polynomial.mul_coeff_zero, hz.1, mul_zero], fun d ↦ ?_⟩
  rw [Polynomial.coeff_mul]
  refine Submodule.sum_mem _ fun ⟨p, q⟩ hpq ↦ ?_
  replace hpq := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
  rcases q with _ | e
  · rw [hz.1, mul_zero]
    exact Submodule.zero_mem _
  · rw [← show p + e = d by lia]
    exact ext_mul_le_left g p e (Submodule.mul_mem_mul (coeff_degreeMap_mem a p) (hz.2 e))

/-- If `z` has no degree-`0` part and its degree-`(d+1)` part lies in `rangeSubmodule * ∧^d`, then
the same holds for `z * b`. -/
private theorem degree_mul_right (g : M₂ →ₗ[R] M₁) (b : ExteriorAlgebra R M₁)
    {z : ExteriorAlgebra R M₁} (hz : (degreeMap z).coeff 0 = 0 ∧
      ∀ d : ℕ, (degreeMap z).coeff (d + 1) ∈ rangeSubmodule g * ⋀[R]^d M₁) :
    (degreeMap (z * b)).coeff 0 = 0 ∧
      ∀ d : ℕ, (degreeMap (z * b)).coeff (d + 1) ∈ rangeSubmodule g * ⋀[R]^d M₁ := by
  rw [map_mul]
  refine ⟨by rw [Polynomial.mul_coeff_zero, hz.1, zero_mul], fun d ↦ ?_⟩
  rw [Polynomial.coeff_mul]
  refine Submodule.sum_mem _ fun ⟨p, q⟩ hpq ↦ ?_
  replace hpq := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
  rcases p with _ | e
  · rw [hz.1, zero_mul]
    exact Submodule.zero_mem _
  · rw [← show e + q = d by lia]
    exact ext_mul_le_right g e q (Submodule.mul_mem_mul (hz.2 e) (coeff_degreeMap_mem b q))

/-- The graded decomposition of (two-sided) ideal elements: an element of `I` has no degree-`0`
part, and its degree-`(d+1)` part lies in `rangeSubmodule * ∧^d`. -/
theorem rangeIdeal_degree (g : M₂ →ₗ[R] M₁) {z : ExteriorAlgebra R M₁} (hz : z ∈ rangeIdeal g) :
    (degreeMap z).coeff 0 = 0 ∧
      ∀ d : ℕ, (degreeMap z).coeff (d+1) ∈ rangeSubmodule g * ⋀[R]^d M₁ := by
  rw [rangeIdeal] at hz
  induction hz using TwoSidedIdeal.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [degreeMap_ι]
    refine ⟨by simp, fun d ↦ ?_⟩
    rw [Polynomial.coeff_C_mul_X]
    refine ite_zero_mem _ fun h ↦ ?_
    obtain rfl := Nat.succ.inj h
    rw [ExteriorAlgebra.exteriorPower, pow_zero, Submodule.mul_one]
    exact LinearMap.mem_range_self (ExteriorAlgebra.ι R ∘ₗ g) a
  | zero => simp
  | add x y hx hy ihx ihy =>
    refine ⟨by rw [map_add, Polynomial.coeff_add, ihx.1, ihy.1, add_zero], fun d ↦ ?_⟩
    rw [map_add degreeMap, Polynomial.coeff_add]
    exact Submodule.add_mem _ (ihx.2 d) (ihy.2 d)
  | neg x hx ih =>
    refine ⟨by rw [map_neg, Polynomial.coeff_neg, ih.1, neg_zero], fun d ↦ ?_⟩
    rw [map_neg degreeMap, Polynomial.coeff_neg]
    exact Submodule.neg_mem _ (ih.2 d)
  | left_absorb a x hx ih => exact degree_mul_left g a ih
  | right_absorb b x hx ih => exact degree_mul_right g b ih

end Degree

end ExtPow

/-! ### Exactness for exterior powers -/

/-- If `range g ≤ ker f`, then `range (beta k g) ≤ ker (⋀ᵏ⁺¹ f)`. -/
theorem exterior_im_beta_le_ker
    {R : Type*} [CommRing R]
    {M M₁ M₂ : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hexact : LinearMap.range g ≤ LinearMap.ker f)
    (k : ℕ) :
    LinearMap.range (beta k g) ≤ LinearMap.ker (exteriorPower.map (k+1) f) := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  induction x using TensorProduct.inductionOn with
  | tmul m₂ y =>
    have hfg : f (g m₂) = 0 :=
      LinearMap.mem_ker.mp (hexact (LinearMap.mem_range_self g m₂))
    rw [← Submodule.coe_eq_zero, exteriorPower.coe_map, beta_tmul, map_mul,
      ExteriorAlgebra.map_apply_ι, hfg, map_zero, zero_mul]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, add_zero]

/-- If `f` is surjective and `ker f ≤ range g`, then `ker (⋀ᵏ⁺¹ f) ≤ range (beta k g)`. -/
theorem exterior_ker_le_im_beta
    {R : Type*} [CommRing R]
    {M M₁ M₂ : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.ker f ≤ LinearMap.range g)
    (k : ℕ) :
    LinearMap.ker (exteriorPower.map (k+1) f) ≤ LinearMap.range (beta k g) := by
  rintro ⟨z, hz⟩ hker
  have hz0 : ExteriorAlgebra.map f z = 0 := by
    have h2 := Subtype.ext_iff.mp (LinearMap.mem_ker.mp hker)
    rw [exteriorPower.coe_map] at h2
    simpa using h2
  have hzI : z ∈ ExtPow.rangeIdeal g := ExtPow.ker_extMap_le_rangeIdeal g f hf hexact hz0
  have hcoeff : (ExtPow.degreeMap z).coeff (k+1) ∈ ExtPow.rangeSubmodule g * ⋀[R]^k M₁ :=
    (ExtPow.rangeIdeal_degree g hzI).right k
  have hzeq : (ExtPow.degreeMap z).coeff (k+1) = z := by
    rw [ExtPow.degreeMap_eq_of_mem (k+1) z hz, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp
  rw [hzeq, ← ExtPow.range_beta_map k g] at hcoeff
  obtain ⟨_, ⟨t, rfl⟩, hvz⟩ := hcoeff
  exact ⟨t, Subtype.ext hvz⟩

/-- For an exact sequence `M₂ → M₁ → M → 0` the sequence `M₂ ⊗ ⋀ᵏ(M₁) → ⋀ᵏ⁺¹(M₁) → ⋀ᵏ⁺¹(M) → 0` is
exact. See also [SGA, 6 V 2.2.1]. -/
theorem exterior_power_presentation
    {R : Type*} [CommRing R]
    {M M₁ M₂ : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂]
    (g : M₂ →ₗ[R] M₁) (f : M₁ →ₗ[R] M)
    (hf : Function.Surjective f) (hexact : LinearMap.range g = LinearMap.ker f)
    (k : ℕ) :
    Function.Surjective (exteriorPower.map (k+1) f) ∧
      LinearMap.range (beta k g) = LinearMap.ker (exteriorPower.map (k+1) f) :=
  ⟨exteriorPower.map_surjective hf, le_antisymm (exterior_im_beta_le_ker g f hexact.le k)
    (exterior_ker_le_im_beta g f hf hexact.ge k)⟩
