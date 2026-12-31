/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/VanishingAfterBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Base changes on which a linear map is zero or an isomorphism

## Main results

* `Module.exists_ideal_rTensor_eq_zero_iff_map_eq_bot`: let `u : M → N` be a linear map with `N`
  projective. There is an ideal `I` of `A` such that `u ⊗ B` is zero if and only if `I B = 0`.
* `Module.exists_ideal_bijective_rTensor_iff_map_eq_bot`: let `u : M → N` be surjective with `M`
  projective. There is an ideal `I` of `A` such that `u ⊗ B` is an isomorphism if and only if
  `I B = 0`.

## References

* [Stacks Project, Tag 083L](https://stacks.math.columbia.edu/tag/083L)
* [Stacks Project, Tag 05PE](https://stacks.math.columbia.edu/tag/05PE)
-/

@[expose] public section

namespace Module

universe u v w x

/-- Let `f : M → N` be a linear map to a projective module.  There is an ideal `I` of `A` such that
for every `A`-algebra `B` the map `f ⊗ B` is zero if and only if `I B = 0`. -/
@[stacks 083L]
theorem exists_ideal_rTensor_eq_zero_iff_map_eq_bot
    {A : Type u} [CommRing A]
    {M : Type v} [AddCommGroup M] [Module A M]
    {N : Type w} [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) (hN : Module.Projective A N) :
    ∃ I : Ideal A, ∀ (B : Type x) [CommRing B] (φ : A →+* B),
      letI := φ.toAlgebra
      f.rTensor B = 0 ↔ Ideal.map φ I = ⊥ := by
  classical
  obtain ⟨s, hs⟩ := (Module.projective_def (R := A) (P := N)).mp hN
  refine ⟨Ideal.span (Set.range (fun p : M × N => s (f p.1) p.2)), ?_⟩
  intro B _ φ
  let := φ.toAlgebra
  have hφ : algebraMap A B = φ := rfl
  rw [Ideal.map_eq_bot_iff_le_ker, Ideal.span_le, Set.range_subset_iff]
  change f.rTensor B = 0 ↔ ∀ p : M × N, φ ((s (f p.1)) p.2) = 0
  constructor
  · intro hf p
    have ht : (s (f p.1)) ⊗ₜ[A] (1 : B) = 0 := by
      simpa using congrArg (fun t => s.rTensor B t)
        (LinearMap.congr_fun hf (p.1 ⊗ₜ[A] (1 : B)))
    have h := congrArg (fun t : (TensorProduct A (N →₀ A) B) =>
      (TensorProduct.finsuppScalarLeft A B N t) p.2) ht
    simpa [TensorProduct.finsuppScalarLeft_apply_tmul_apply, Algebra.smul_def, hφ] using h
  · intro hc
    have ht (m : M) (b : B) : (s (f m)) ⊗ₜ[A] b = 0 := by
      apply (TensorProduct.finsuppScalarLeft A B N).injective
      ext i
      simp [TensorProduct.finsuppScalarLeft_apply_tmul_apply,
        Algebra.smul_def, hφ, hc (m, i)]
    ext m b
    simpa [LinearMap.rTensor_tmul, hs (f m)] using congrArg
      (fun t : (TensorProduct A (N →₀ A) B) =>
        (Finsupp.linearCombination A (id : N → N)).rTensor B t) (ht m b)

variable (A : Type u) [CommRing A]
variable (M : Type v) [AddCommGroup M] [Module A M]
variable (N : Type w) [AddCommGroup N] [Module A N]

/-- Let `u : M → N` be a surjective linear map from a projective module.  There is an ideal `I` of
`A` such that for every `A`-algebra `B` the map `u ⊗ B` is bijective if and only if `I B = 0`. -/
@[stacks 05PE]
theorem exists_ideal_bijective_rTensor_iff_map_eq_bot
    (u : M →ₗ[A] N) (hu : Function.Surjective u) [Module.Projective A M] :
    ∃ I : Ideal A, ∀ (B : Type*) [CommRing B] [Algebra A B],
      Function.Bijective (u.rTensor B) ↔ Ideal.map (algebraMap A B) I = ⊥ := by
  let _ : AddCommMonoid (LinearMap.ker u) :=
    (LinearMap.ker u).addCommGroup.toAddCommMonoid
  obtain ⟨I, hI⟩ := exists_ideal_rTensor_eq_zero_iff_map_eq_bot (LinearMap.ker u).subtype
    inferInstance
  refine ⟨I, fun B _ _ => ?_⟩
  rw [show Function.Bijective (u.rTensor B) ↔ Function.Injective (u.rTensor B) from
    and_iff_left (LinearMap.rTensor_surjective B hu), ← LinearMap.ker_eq_bot,
    (rTensor_exact B (LinearMap.exact_subtype_ker_map u) hu).linearMap_ker_eq,
    LinearMap.range_eq_bot]
  have hi := hI B (algebraMap A B)
  rwa [show (algebraMap A B).toAlgebra = _ from toAlgebra_algebraMap] at hi

end Module
