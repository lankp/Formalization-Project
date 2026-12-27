/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Toric.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import FourierMukai.Toric.Cone
import FourierMukai.Toric.CutFan
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# The rings of the two halves of a cone

Let `σ` be a cone of $K ⊗ \mathrm{Hom}(M, ℤ)$ and `u` an element of `M`.  The hyperplane $H_u^0$
cuts `σ` into the cones $σ ∩ H_u^+$ and $σ ∩ H_u^-$ with intersection $σ ∩ H_u^0$.  This file has
the properties of the monoid algebras of these cones that are used for the morphism of toric schemes
given by the fan of the cones $σ ∩ H_u^s$.

## Main results

* `FourierMukai.Toric.exists_map_sub_map_eq` and
  `FourierMukai.Toric.existsUnique_map_eq_and_map_eq`: the sequence
  $0 → R[S_σ] → R[S_{σ ∩ H_u^+}] ⊕ R[S_{σ ∩ H_u^-}] → R[S_{σ ∩ H_u^0}] → 0$ is exact.
* `FourierMukai.Toric.IsRationalCone.finite_eval₂RingHom`: the homomorphism
  $R[S_σ][t] → R[S_{σ ∩ H_u^+}]$ that maps `t` to $χ^u$ is finite.

## References

* [Lan26m] P. Lank, Lemma B.6.
-/

public section

open Polynomial
open scoped TensorProduct

namespace FourierMukai.Toric

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M]
  {σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}

/-- The inclusion of the monoid algebras of two cones. -/
local notation "φ[" h "]" =>
  AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion (dualMonoid_anti h))

theorem inf_signedHalfSpace_zero_le (σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)) (u : M)
    (s : SignType) :
    σ ⊓ signedHalfSpace u 0 ≤ σ ⊓ signedHalfSpace u s :=
  inf_le_inf_left σ fun v hv ↦ by
    simp [mem_signedHalfSpace, mem_signedHalfSpace_zero.1 hv]

/-- **The Čech complex of the two halves of a cone, degree one**: every element of
$R[S_{σ ∩ H_u^0}]$ is a difference of elements of $R[S_{σ ∩ H_u^+}]$ and $R[S_{σ ∩ H_u^-}]$, because
$S_{σ ∩ H_u^0} = S_{σ ∩ H_u^+} ∪ S_{σ ∩ H_u^-}$. -/
theorem exists_map_sub_map_eq (σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)) (u : M)
    (c : AddMonoidAlgebra R (dualMonoid (σ ⊓ signedHalfSpace u 0))) :
    ∃ c₁ c₂, φ[inf_signedHalfSpace_zero_le σ u 1] c₁ -
      φ[inf_signedHalfSpace_zero_le σ u (-1)] c₂ = c := by
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by simp only [map_add]; ring⟩
  | single m r =>
    obtain ⟨m, hm⟩ := m
    obtain h | h := (coe_dualMonoid_inf_signedHalfSpace_zero σ u).le hm
    · exact ⟨.single ⟨m, h⟩ r, 0, by simp [AddSubmonoid.inclusion]⟩
    · refine ⟨0, -.single ⟨m, h⟩ r, ?_⟩
      rw [map_neg, map_zero, sub_neg_eq_add, zero_add]
      simp [AddSubmonoid.inclusion]

/-- **The Čech complex of the two halves of a cone, degree zero**: elements of
$R[S_{σ ∩ H_u^+}]$ and $R[S_{σ ∩ H_u^-}]$ with the same image in $R[S_{σ ∩ H_u^0}]$ come from
exactly one element of $R[S_σ]$, because $S_σ = S_{σ ∩ H_u^+} ∩ S_{σ ∩ H_u^-}$. -/
theorem existsUnique_map_eq_and_map_eq (σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)) (u : M)
    (c₁ : AddMonoidAlgebra R (dualMonoid (σ ⊓ signedHalfSpace u 1)))
    (c₂ : AddMonoidAlgebra R (dualMonoid (σ ⊓ signedHalfSpace u (-1))))
    (h : φ[inf_signedHalfSpace_zero_le σ u 1] c₁ = φ[inf_signedHalfSpace_zero_le σ u (-1)] c₂) :
    ∃! d : AddMonoidAlgebra R (dualMonoid σ),
      φ[(inf_le_left : σ ⊓ signedHalfSpace u 1 ≤ σ)] d = c₁ ∧
        φ[(inf_le_left : σ ⊓ signedHalfSpace u (-1) ≤ σ)] d = c₂ := by
  have hinj {α β : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} (h : α ≤ β) :
      Function.Injective φ[h] :=
    AddMonoidAlgebra.mapDomain_injective (AddSubmonoid.inclusion_injective _)
  have hc : (c₁.coeff.support : Set (dualMonoid (σ ⊓ signedHalfSpace u 1))) ⊆
      Set.range (AddSubmonoid.inclusion (dualMonoid_anti inf_le_left)) := by
    rintro ⟨m, hm⟩ hc
    have h1 : c₁.coeff ⟨m, hm⟩ = (φ[inf_signedHalfSpace_zero_le σ u 1] c₁).coeff
        ⟨m, dualMonoid_anti (inf_signedHalfSpace_zero_le σ u 1) hm⟩ :=
      (Finsupp.mapDomain_apply_of_injective (AddSubmonoid.inclusion_injective
        (dualMonoid_anti (inf_signedHalfSpace_zero_le σ u 1))) _ ⟨m, hm⟩).symm
    by_contra h2
    have h3 : m ∉ dualMonoid (σ ⊓ signedHalfSpace u (-1)) := fun h4 ↦
      h2 ⟨⟨m, (dualMonoid_eq_inf σ u).ge ⟨hm, h4⟩⟩, rfl⟩
    refine Finsupp.mem_support_iff.1 hc (h1.trans
      ((congrArg (fun x : AddMonoidAlgebra R _ ↦ x.coeff _) h).trans
        (Finsupp.mapDomain_of_notMem_range _ _ ?_)))
    rintro ⟨x, hx⟩
    have hx' : x.1 = m := congrArg Subtype.val hx
    exact h3 (hx' ▸ x.2)
  let d := AddMonoidAlgebra.comapDomain _ (AddSubmonoid.inclusion_injective
    (dualMonoid_anti (inf_le_left : σ ⊓ signedHalfSpace u 1 ≤ σ))) c₁
  have hd : φ[(inf_le_left : σ ⊓ signedHalfSpace u 1 ≤ σ)] d = c₁ :=
    AddMonoidAlgebra.mapDomain_comapDomain hc _
  refine ⟨d, ⟨hd, hinj (inf_signedHalfSpace_zero_le σ u (-1)) ?_⟩,
    fun d' h' ↦ hinj inf_le_left (h'.1.trans hd.symm)⟩
  rw [← h, ← hd, ← RingHom.comp_apply, ← RingHom.comp_apply,
    ← AddMonoidAlgebra.mapDomainRingHom_comp, ← AddMonoidAlgebra.mapDomainRingHom_comp]
  rfl

/-- **The ring of a half of a cone** [Lan26m, proof of Lemma B.6]: let `σ` be a rational cone and
$τ = σ ∩ H_u^+$.  The homomorphism of $R[S_σ]$-algebras $R[S_σ][t] → R[S_τ]$ that maps `t` to $χ^u$
is finite: every $χ^m$ with $m ∈ S_τ$ satisfies an equation $(χ^m)^k = χ^{km - lu} (χ^u)^l$ with
$k ≥ 1$ and $km - lu ∈ S_σ$, and $S_τ$ is finitely generated. -/
theorem IsRationalCone.finite_eval₂RingHom [Module.Free ℤ M] [Module.Finite ℤ M]
    (hσ : IsRationalCone σ) {u : M} (h : σ ⊓ signedHalfSpace u 1 = τ) (hle : τ ≤ σ)
    (hu : u ∈ dualMonoid τ) :
    (eval₂RingHom φ[hle] (.single (⟨u, hu⟩ : dualMonoid τ) (1 : R))).Finite := by
  subst h
  set f := eval₂RingHom φ[hle]
    (.single (⟨u, hu⟩ : dualMonoid (σ ⊓ signedHalfSpace u 1)) (1 : R)) with hf
  have hfg := (hσ.inf_signedHalfSpace u 1).fg_dualMonoid
  have : AddMonoid.FG (dualMonoid (σ ⊓ signedHalfSpace u 1)) :=
    (AddMonoid.fg_iff_addSubmonoid_fg _).2 hfg
  have h1 : f.comp (C.comp (algebraMap R (AddMonoidAlgebra R (dualMonoid σ)))) =
      algebraMap R (AddMonoidAlgebra R (dualMonoid (σ ⊓ signedHalfSpace u 1))) := by
    ext r
    simp [hf]
  refine RingHom.IsIntegral.to_finite (fun x ↦ ?_) (RingHom.FiniteType.of_comp_finiteType
    (f := C.comp (algebraMap R (AddMonoidAlgebra R (dualMonoid σ)))) ?_)
  · induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact f.isIntegralElem_zero
    | add x y hx hy => exact RingHom.IsIntegralElem.add f hx hy
    | single m r =>
      obtain ⟨m, hm⟩ := m
      obtain ⟨k, l, hk, hkl⟩ := hσ.exists_nsmul_sub_nsmul_mem_dualMonoid hm
      have hk' : (AddMonoidAlgebra.single (⟨m, hm⟩ :
          dualMonoid (σ ⊓ signedHalfSpace u 1)) r) ^ k =
          f (C (.single ⟨k • m - l • u, hkl⟩ (r ^ k)) * X ^ l) := by
        simp only [hf, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow,
          AddMonoidAlgebra.single_pow, one_pow]
        rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
          AddMonoidAlgebra.single_mul_single, mul_one]
        congr 1
        exact Subtype.ext (sub_add_cancel (k • m) (l • u)).symm
      algebraize [f]
      exact IsIntegral.of_pow (R := (AddMonoidAlgebra R (dualMonoid σ))[X]) hk
        (hk' ▸ f.isIntegralElem_map)
  · rw [h1]
    exact (RingHom.finiteType_algebraMap).2 inferInstance

end FourierMukai.Toric
