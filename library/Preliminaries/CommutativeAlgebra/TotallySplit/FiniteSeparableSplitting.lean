/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/TotallySplit/FiniteSeparableSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.TotallySplit

/-!
# Splitting of finite étale algebras

Let `A` be a finite étale algebra of dimension `d` over a field `K`.

## Main results

* `DCAG.TotallySplit.exists_finiteSeparable_isFiniteSplit_tensorProduct`: `K' ⊗_K A` is totally
  split for some finite separable extension `K'/K`.
* `DCAG.TotallySplit.nonempty_algEquiv_fun_of_isFiniteSplit`: then it is isomorphic to `K'^d`.
* `DCAG.TotallySplit.exists_injective_algHom_of_algEquiv_fun`,
  `DCAG.TotallySplit.exists_finiteSeparable_injective_algHom`: it has `d` different `K'`-points.

## References

* [Stacks Project, Tag 00U3](https://stacks.math.columbia.edu/tag/00U3)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public section

open TensorProduct

universe u

namespace DCAG.TotallySplit

/-- A finite étale algebra over a field becomes totally split after a finite separable extension
of that field. -/
theorem exists_finiteSeparable_isFiniteSplit_tensorProduct {K A : Type u} [Field K]
    [CommRing A] [Algebra K A] [Module.Finite K A] [Algebra.Etale K A] :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : Module.Finite K K')
      (_ : Algebra.IsSeparable K K'), Algebra.IsFiniteSplit K' (K' ⊗[K] A) := by
  obtain ⟨T, _, _, hff, hfinT, hetT, hsplit⟩ :=
    Algebra.IsFiniteSplit.exists_tensorProduct_of_etale (R := K) (S := A)
      (n := Module.finrank K A) (by simp [Module.rankAtStalk_eq_finrank_of_free])
  obtain ⟨I, _, L, _, _, e, hL⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K T).mp hetT
  have hT : Nontrivial T := by
    have h1 : Nontrivial (T ⊗[K] K) := inferInstance
    exact (TensorProduct.rid K T).toEquiv.symm.nontrivial
  have : Nonempty I := by
    by_contra h
    simp only [not_nonempty_iff] at h
    have : Subsingleton (∀ i, L i) := inferInstance
    exact (not_subsingleton T) e.toEquiv.subsingleton
  obtain ⟨i⟩ := ‹Nonempty I›
  let f : T →ₐ[K] L i := (Pi.evalAlgHom K _ i).comp e.toAlgHom
  algebraize [f.toRingHom]
  have : IsScalarTower K T (L i) := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  exact ⟨L i, inferInstance, inferInstance, (hL i).1, (hL i).2,
    Algebra.IsFiniteSplit.of_algEquiv (Algebra.TensorProduct.cancelBaseChange K T (L i) (L i) A)⟩

/-- The number of factors of a totally split base change is the dimension of the algebra over
the original field. -/
theorem nonempty_algEquiv_fun_of_isFiniteSplit {K K' A : Type u} [Field K] [Field K']
    [Algebra K K'] [CommRing A] [Algebra K A] [Module.Finite K A]
    [Algebra.IsFiniteSplit K' (K' ⊗[K] A)] :
    Nonempty ((K' ⊗[K] A) ≃ₐ[K'] (Fin (Module.finrank K A) → K')) := by
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun K' (K' ⊗[K] A)
  have h : n = Module.finrank K A := by
    have h1 : Module.finrank K' (K' ⊗[K] A) = Module.finrank K A := Module.finrank_baseChange
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi] at h1
    simpa using h1
  exact ⟨h ▸ e⟩

/-- An algebra isomorphic to `d` copies of the base field has `d` pairwise distinct rational
points. -/
theorem exists_injective_algHom_of_algEquiv_fun {K' R : Type u} [Field K'] [CommRing R]
    [Algebra K' R] (d : ℕ) (e : R ≃ₐ[K'] (Fin d → K')) :
    ∃ w : Fin d → (R →ₐ[K'] K'), Function.Injective w := by
  refine ⟨fun k ↦ (Pi.evalAlgHom K' _ k).comp e.toAlgHom, fun k l hkl ↦ ?_⟩
  by_contra hne
  have hall : ∀ x : R, e x k = e x l := fun x ↦
    congrArg (fun φ : R →ₐ[K'] K' ↦ φ x) hkl
  have h := hall (e.symm (Pi.single k 1))
  rw [AlgEquiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h
  exact one_ne_zero h

/-- A finite étale algebra of dimension `d` over a field has `d` pairwise distinct rational
points after a finite separable extension of that field. -/
theorem exists_finiteSeparable_injective_algHom {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] [Module.Finite K A] [Algebra.Etale K A] :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (_ : Module.Finite K K')
      (_ : Algebra.IsSeparable K K')
      (w : Fin (Module.finrank K A) → ((K' ⊗[K] A) →ₐ[K'] K')), Function.Injective w := by
  obtain ⟨K', _, _, _, _, hsplit⟩ :=
    exists_finiteSeparable_isFiniteSplit_tensorProduct (K := K) (A := A)
  obtain ⟨e⟩ := nonempty_algEquiv_fun_of_isFiniteSplit (K := K) (K' := K') (A := A)
  obtain ⟨w, hw⟩ := exists_injective_algHom_of_algEquiv_fun (Module.finrank K A) e
  exact ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, w, hw⟩

end DCAG.TotallySplit
