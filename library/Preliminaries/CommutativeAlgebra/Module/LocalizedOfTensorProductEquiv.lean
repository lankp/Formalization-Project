/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localized modules from an isomorphism with a base change

Let $B$ be an $A$-algebra and $\Theta \colon B \otimes_A E \cong E'$ an isomorphism of $B$-modules.
The map $x \mapsto \Theta(1 \otimes x)$ is recorded.  When $B = A_t$ and $t$ acts on $E$ and $E'$ as
a power of an element $s$ of another ring $R$, this map is the localization of the $R$-module $E$ at
$s$.

## Main definitions

* `LinearEquiv.compMkOne`: the map $x \mapsto \Theta(1 \otimes x)$.

## Main results

* `IsLocalizedModule.powers_of_tensorProduct_linearEquiv`: this map is a localization at $s$.

## Tags

localized module, base change
-/

@[expose] public section

open TensorProduct

noncomputable section

namespace LinearEquiv

variable {A B E F E' F' : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup E]
  [Module A E] [AddCommGroup F] [Module A F] [AddCommGroup E'] [Module B E'] [AddCommGroup F']
  [Module B F']

/-- For an $A$-algebra $B$ and a $B$-linear isomorphism $\Theta \colon B \otimes_A E \cong E'$, the
map $E \to E'$, $x \mapsto \Theta(1 \otimes x)$. -/
def compMkOne (Θ : B ⊗[A] E ≃ₗ[B] E') : E →+ E' :=
  Θ.toLinearMap.toAddMonoidHom.comp (TensorProduct.mk A B E 1).toAddMonoidHom

/-- The definition of `compMkOne`. -/
theorem compMkOne_apply (Θ : B ⊗[A] E ≃ₗ[B] E') (x : E) : Θ.compMkOne x = Θ (1 ⊗ₜ x) := rfl

/-- The map `compMkOne` is semilinear. -/
theorem compMkOne_smul (Θ : B ⊗[A] E ≃ₗ[B] E') (a : A) (x : E) :
    Θ.compMkOne (a • x) = algebraMap A B a • Θ.compMkOne x := by
  rw [compMkOne_apply, compMkOne_apply, TensorProduct.tmul_smul, ← algebraMap_smul B, map_smul]

/-- The map `compMkOne` of an isomorphism composed with isomorphisms of the two modules. -/
theorem compMkOne_baseChange_trans (Θ : B ⊗[A] F ≃ₗ[B] F') (e : E ≃ₗ[A] F) (g : F' ≃ₗ[B] E')
    (x : E) : (LinearEquiv.baseChange A B E F e ≪≫ₗ Θ ≪≫ₗ g).compMkOne x = g (Θ.compMkOne (e x)) :=
  rfl

end LinearEquiv

/-- If $c$ acts as $s^m$, then $c^n$ acts as $s^{mn}$. -/
private lemma pow_smul_eq_of_smul_eq {C R E : Type*} [Monoid C] [Monoid R] [MulAction C E]
    [MulAction R E] {c : C} {s : R} {m : ℕ} (h : ∀ x : E, c • x = s ^ m • x) (n : ℕ) (x : E) :
    c ^ n • x = s ^ (m * n) • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, h, ← mul_smul, ← pow_add, Nat.mul_succ, add_comm]

/-- Let $B = A_t$, let $E$ be an $A$-module, $E'$ a $B$-module and $\Theta \colon B \otimes_A E
\cong E'$ an isomorphism of $B$-modules.  Let another ring $R$ act on $E$ and $E'$, such that $t$
acts on both as $s^m$ for some $s \in R$ which acts invertibly on $E'$.  Then an $R$-linear map $E
\to E'$ with $x \mapsto \Theta(1 \otimes x)$ is the localization of $E$ at $s$. -/
theorem IsLocalizedModule.powers_of_tensorProduct_linearEquiv {A B R E E' : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [CommRing R] [AddCommGroup E] [Module A E] [Module R E]
    [AddCommGroup E'] [Module B E'] [Module R E'] (t : A) [IsLocalization.Away t B] (s : R) (m : ℕ)
    (Θ : B ⊗[A] E ≃ₗ[B] E') (h₁ : ∀ x : E, t • x = s ^ m • x)
    (h₂ : ∀ y : E', algebraMap A B t • y = s ^ m • y)
    (hs : IsUnit (algebraMap R (Module.End R E') s)) (l : E →ₗ[R] E')
    (hl' : ∀ x, l x = Θ.compMkOne x) : IsLocalizedModule (Submonoid.powers s) l := by
  have hl (x) : l x = Θ (1 ⊗ₜ x) := hl' x
  have h₁' := pow_smul_eq_of_smul_eq h₁
  have h₂' := pow_smul_eq_of_smul_eq h₂
  refine ⟨?_, fun y ↦ ?_, fun {x₁ x₂} h ↦ ?_⟩
  · rintro ⟨_, n, rfl⟩
    exact (map_pow (algebraMap R (Module.End R E')) s n).symm ▸ hs.pow n
  · obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalizedModule.surj (Submonoid.powers t)
      (TensorProduct.mk A B E 1) (Θ.symm y)
    refine ⟨(x, ⟨s ^ (m * n), m * n, rfl⟩), ?_⟩
    have h' : algebraMap A B t ^ n • Θ.symm y = 1 ⊗ₜ x := by
      rw [← map_pow, algebraMap_smul]
      exact h
    have h'' := congrArg Θ h'
    rw [map_smul, Θ.apply_symm_apply, h₂'] at h''
    exact h''.trans (hl x).symm
  · rw [hl, hl] at h
    obtain ⟨⟨_, n, rfl⟩, h⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers t)
      (f := TensorProduct.mk A B E 1) (Θ.injective h)
    exact ⟨⟨s ^ (m * n), m * n, rfl⟩, (h₁' n x₁).symm.trans (h.trans (h₁' n x₂))⟩
