/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/Quotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Exactness
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup

/-!
# Adic completeness from a quotient

## Main results

* `IsAdicComplete.of_quotient`: a Noetherian ring `A` that is `I`-adically complete, with `A ⧸ I`
  `J`-adically complete, is `J`-adically complete.

## References

* [Stacks Project, Tag 0DYC](https://stacks.math.columbia.edu/tag/0DYC)
-/

@[expose] public section

namespace DCAG.AdicCompletion.QuotientDescent

open Submodule _root_.AdicCompletion

section

variable {A : Type*} [CommRing A]

/-- If `I ≤ jacobson ⊥` and the image of `J` in `A ⧸ I` lies in `jacobson ⊥`, then
`J ≤ jacobson ⊥`. -/
private theorem le_jacobson_bot_of_map_le (I J : Ideal A) (hI : I ≤ (⊥ : Ideal A).jacobson)
    (hJ : J.map (Ideal.Quotient.mk I) ≤ (⊥ : Ideal (A ⧸ I)).jacobson) :
    J ≤ (⊥ : Ideal A).jacobson := by
  have := isLocalHom_of_le_jacobson_bot I hI
  intro x hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  refine isUnit_of_map_unit (Ideal.Quotient.mk I) _ ?_
  simpa using Ideal.mem_jacobson_bot.mp (hJ (Ideal.mem_map_of_mem _ hx)) (Ideal.Quotient.mk I y)

/-- Over a Noetherian ring, the `J`-adic completion of a finite module `M` is `I`-adically
separated as soon as `I ≤ jacobson ⊥`, even though it is not itself a finite module: every
component of an element of `⋂ₖ Iᵏ • Mˆ` lies in `⋂ₖ Iᵏ • (M ⧸ JⁿM) = 0`. -/
private theorem isHausdorff_adicCompletion [IsNoetherianRing A] (I J : Ideal A) (M : Type*)
    [AddCommGroup M] [Module A M] [Module.Finite A M] (hI : I ≤ (⊥ : Ideal A).jacobson) :
    IsHausdorff I (AdicCompletion J M) := by
  refine ⟨fun x hx ↦ AdicCompletion.ext fun n ↦ ?_⟩
  rw [AdicCompletion.val_zero_apply, ← AdicCompletion.eval_apply]
  refine (IsHausdorff.of_le_jacobson I _ hI).haus _ fun k ↦ SModEq.zero.mpr ?_
  have hmap : (I ^ k • ⊤ : Submodule A (AdicCompletion J M)).map (eval J M n) ≤ I ^ k • ⊤ := by
    rw [Submodule.map_smul'', Submodule.map_top]
    exact smul_mono_right _ le_top
  exact hmap (Submodule.mem_map_of_mem (SModEq.zero.mp (hx k)))

/-- For a finitely generated ideal `I`, the `J`-adic completion of `I` maps into `I • Aˆ`: a
surjection `Aʳ → I` turns the inclusion `I → A` into `∑ sᵢ • projᵢ` with `sᵢ ∈ I`, and `J`-adic
completion is linear in the map. -/
theorem map_subtype_mem_smul_top (I J : Ideal A) (hI : I.FG)
    (z : AdicCompletion J (I : Submodule A A)) :
    AdicCompletion.map J (Submodule.subtype (I : Submodule A A)) z
      ∈ I • (⊤ : Submodule A (AdicCompletion J A)) := by
  have : Module.Finite A (I : Submodule A A) := Module.Finite.iff_fg.mpr hI
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := (I : Submodule A A))
  have hψ : Function.Surjective (Fintype.linearCombination A s) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]
  have hcomp : Submodule.subtype (I : Submodule A A) ∘ₗ Fintype.linearCombination A s
      = ∑ i, (s i : A) • (LinearMap.proj i : (Fin r → A) →ₗ[A] A) := by
    ext c
    simp [Fintype.linearCombination, Pi.single_apply]
  obtain ⟨w, rfl⟩ := AdicCompletion.map_surjective J hψ z
  rw [AdicCompletion.map_comp_apply, hcomp, _root_.map_sum]
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (s i).2 Submodule.mem_top

/-- If `A` is Noetherian and `A ⧸ I` is `J`-adically precomplete, then `A` maps onto `Aˆ ⧸ I Aˆ`,
where `Aˆ` is the `J`-adic completion of `A`. -/
private theorem surjective_mkQ_comp_of [IsNoetherianRing A] (I J : Ideal A)
    [IsPrecomplete J (A ⧸ I)] :
    Function.Surjective
      ((I • (⊤ : Submodule A (AdicCompletion J A))).mkQ ∘ₗ AdicCompletion.of J A) := by
  intro y
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨c, hc⟩ := AdicCompletion.of_surjective J (A ⧸ I)
    (AdicCompletion.map J (mkQ (I : Submodule A A)) b)
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective (I : Submodule A A) c
  refine ⟨a, (Submodule.Quotient.eq _).mpr ?_⟩
  have hker : AdicCompletion.map J (mkQ (I : Submodule A A))
      (b - AdicCompletion.of J A a) = 0 := by
    rw [map_sub, AdicCompletion.map_of, ← hc, sub_self]
  obtain ⟨z, hz⟩ := (AdicCompletion.map_exact (I := J) (Submodule.injective_subtype _)
    (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) _).mp hker
  rw [← neg_sub b, ← hz]
  exact neg_mem (map_subtype_mem_smul_top I J (IsNoetherian.noetherian I) z)

end

/-- Let `A` be a Noetherian ring and let `I`, `J` be ideals of `A`. If `A` is `I`-adically
complete and `A/I` is `J`-adically complete, then `A` is `J`-adically complete. -/
@[stacks 0DYC]
theorem _root_.IsAdicComplete.of_quotient {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I J : Ideal A) [IsAdicComplete I A] (hJ : IsAdicComplete J (A ⧸ I)) :
    IsAdicComplete J A := by
  have hIjac : I ≤ (⊥ : Ideal A).jacobson := IsAdicComplete.le_jacobson_bot I
  have hJjac : J ≤ (⊥ : Ideal A).jacobson :=
    le_jacobson_bot_of_map_le I J hIjac (by
      have : IsAdicComplete (J.map (Ideal.Quotient.mk I)) (A ⧸ I) := by
        rw [← Ideal.Quotient.algebraMap_eq]
        exact (IsAdicComplete.map_algebraMap_iff _ _).mpr hJ
      exact IsAdicComplete.le_jacobson_bot _)
  have : IsPrecomplete J (A ⧸ I) := hJ.toIsPrecomplete
  have : IsHausdorff J A := .of_le_jacobson J A hJjac
  have : IsHausdorff I (AdicCompletion J A) := isHausdorff_adicCompletion I J A hIjac
  have : IsPrecomplete J A :=
    AdicCompletion.of_surjective_iff.mp
      (surjective_of_mkQ_comp_surjective (I := I) (surjective_mkQ_comp_of I J))
  constructor

end DCAG.AdicCompletion.QuotientDescent
