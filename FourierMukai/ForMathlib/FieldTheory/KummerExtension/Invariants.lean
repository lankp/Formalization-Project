/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.FieldTheory.KummerExtension.Defs
public import FourierMukai.Tags.Attribute
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Invariants of the modules $t^a C$ in a Kummer algebra

Let `K` be a field, $x \in K$ nonzero, $L = K[t]/(t^w - x)$, and `C` the integral closure in `L`
of a ring `B` with a homomorphism to `K`.

## Main results

* `AdjoinRoot.autAdjoinRootXPowSubC_mem_cyclicModule`: $t^a C$ is stable under the roots of unity.
* `AdjoinRoot.mem_cyclicModule_and_forall_autAdjoinRootXPowSubC_eq_iff`: its invariants are
  $t^a C \cap K$.
* `AdjoinRoot.algebraMap_mem_cyclicModule_iff`: for an integrally closed domain `B` with fraction
  field `K`, an element `f` of `K` lies in $t^a C$ if and only if $f^w x^{-a} \in B$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.36.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {K : Type*} [Field K] {w : ℕ} {x : K} (hw : w ≠ 0) (hx : x ≠ 0)

@[simp]
theorem val_unitRoot : (unitRoot hw hx : AdjoinRoot (X ^ w - C x)) = root _ := rfl

theorem unitRoot_pow : unitRoot hw hx ^ w = Units.map (algebraMap K _).toMonoidHom (.mk0 x hx) :=
  Units.ext (by simp [root_X_pow_sub_C_pow, algebraMap_eq])

variable (B : Type*) [CommRing B] [Algebra B K] (a : ℤ)

variable {B a} in
/-- An element `f` lies in $t^a C$ if and only if $t^{-a} f$ is integral over `B`. -/
theorem mem_cyclicModule_iff {f : AdjoinRoot (X ^ w - C x)} :
    f ∈ cyclicModule B hw hx a ↔
      IsIntegral B (((unitRoot hw hx ^ a)⁻¹ : (AdjoinRoot (X ^ w - C x))ˣ) * f) := by
  refine Submodule.mem_map.trans ⟨?_, fun h ↦ ⟨_, h, Units.mul_inv_cancel_left _ _⟩⟩
  rintro ⟨c, hc, rfl⟩
  exact (Units.inv_mul_cancel_left (unitRoot hw hx ^ a) c).symm ▸ hc

/-- **Lemma 9.36** (`lem:vanishing-invariants`), stability.

Source statement: "Then, for every integer $a$, the $B$-submodule $t^aC$ of $L$ is stable under
$\mu_w$".

It holds for every ring `B` with a homomorphism to `K`. -/
@[paper Lan26m "lem:vanishing-invariants" "(stable)"]
theorem autAdjoinRootXPowSubC_mem_cyclicModule (θ : rootsOfUnity w K)
    {f : AdjoinRoot (X ^ w - C x)} (hf : f ∈ cyclicModule B hw hx a) :
    autAdjoinRootXPowSubC w x θ f ∈ cyclicModule B hw hx a := by
  let σ := autAdjoinRootXPowSubC w x θ
  let ε : (AdjoinRoot (X ^ w - C x))ˣ := Units.map (algebraMap K _).toMonoidHom θ
  have h1 : Units.map σ.toRingEquiv.toMonoidHom (unitRoot hw hx) = ε * unitRoot hw hx :=
    Units.ext ((autAdjoinRootXPowSubC_root x θ).trans (Algebra.smul_def _ _))
  have h2 : (unitRoot hw hx ^ a)⁻¹ =
      ε ^ a * Units.map σ.toRingEquiv.toMonoidHom (unitRoot hw hx ^ a)⁻¹ := by
    rw [map_inv, map_zpow, h1, mul_zpow, mul_inv, mul_inv_cancel_left]
  have h3 : ε ^ w = 1 := by
    rw [← map_pow, (mem_rootsOfUnity _ _).1 θ.2, map_one]
  rw [mem_cyclicModule_iff] at hf ⊢
  have h4 : IsIntegral B ((ε ^ a : (AdjoinRoot (X ^ w - C x))ˣ) : AdjoinRoot (X ^ w - C x)) :=
    .of_pow (Nat.pos_of_ne_zero hw) (by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, zpow_comm, zpow_natCast, h3, one_zpow,
        Units.val_one]
      exact isIntegral_one)
  rw [h2, Units.val_mul, mul_assoc]
  exact h4.mul ((map_mul σ _ _).symm ▸ hf.map (σ.toAlgHom.restrictScalars B))

/-- **Lemma 9.36** (`lem:vanishing-invariants`), the invariants.

Source statement: "$(t^aC)^{\mu_w} = t^aC \cap K$". -/
@[paper Lan26m "lem:vanishing-invariants" "(invariants)"]
theorem mem_cyclicModule_and_forall_autAdjoinRootXPowSubC_eq_iff {ζ : Kˣ}
    (hζ : IsPrimitiveRoot ζ w) (f : AdjoinRoot (X ^ w - C x)) :
    (f ∈ cyclicModule B hw hx a ∧ ∀ θ, autAdjoinRootXPowSubC w x θ f = f) ↔
      f ∈ cyclicModule B hw hx a ∧ ∃ k, algebraMap K _ k = f :=
  and_congr_right fun _ ↦ forall_autAdjoinRootXPowSubC_eq_iff hζ hw f

/-- **Lemma 9.36** (`lem:vanishing-invariants`), a step of the proof.

Source statement: "$f \in t^aC$ if, and only if, $y := ft^{-a}$ is integral over $B$. We claim that
this holds if, and only if, $y^w = f^wx^{-a}$ lies in $B$." -/
theorem algebraMap_mem_cyclicModule_iff [IsIntegrallyClosed B] [IsFractionRing B K]
    (k : K) : algebraMap K (AdjoinRoot (X ^ w - C x)) k ∈ cyclicModule B hw hx a ↔
      ∃ b : B, algebraMap B K b = k ^ w * x ^ (-a) := by
  have h1 : ((((unitRoot hw hx ^ a)⁻¹ : (AdjoinRoot (X ^ w - C x))ˣ) : AdjoinRoot (X ^ w - C x)) *
      algebraMap K (AdjoinRoot (X ^ w - C x)) k) ^ w =
        algebraMap K (AdjoinRoot (X ^ w - C x)) (k ^ w * x ^ (-a)) := by
    have h2 : ((unitRoot hw hx ^ a)⁻¹) ^ w =
        Units.map (algebraMap K _).toMonoidHom (.mk0 x hx ^ (-a)) := by
      rw [map_zpow, ← unitRoot_pow, ← zpow_neg, ← zpow_natCast, zpow_comm, zpow_natCast]
    rw [mul_pow, ← Units.val_pow_eq_pow_val, h2, map_mul, map_pow, mul_comm]
    exact congrArg (_ * ·) (congrArg (algebraMap K _) (Units.val_zpow_eq_zpow_val _ _))
  have hinj : Function.Injective (algebraMap K (AdjoinRoot (X ^ w - C x))) :=
    of.injective_of_degree_ne_zero (by
      rw [degree_X_pow_sub_C (Nat.pos_of_ne_zero hw)]
      exact_mod_cast hw)
  rw [mem_cyclicModule_iff, ← IsIntegrallyClosed.isIntegral_iff (R := B),
    ← isIntegral_algHom_iff
    (IsScalarTower.toAlgHom B K (AdjoinRoot (X ^ w - C x))) hinj, IsScalarTower.coe_toAlgHom', ← h1]
  exact ⟨fun h ↦ h.pow w, .of_pow (Nat.pos_of_ne_zero hw)⟩

end AdjoinRoot
