/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent

/-!
# Countably generated modules over a Noetherian ring

Over a Noetherian ring the countably generated modules are closed under submodules, quotients and
extensions.  Quotients are AxiomMath's `Module.CountablyGenerated.of_surjective`.

## Main results

* `Module.CountablyGenerated.exists_monotone_fg`: a countably generated module is the union of an
  increasing sequence of finitely generated submodules.
* `Module.CountablyGenerated.of_injective`: submodules, over a Noetherian ring.
* `Module.CountablyGenerated.of_exact`: extensions, over any ring.
* `Module.CountablyGenerated.of_finiteType`: restriction of scalars along an algebra of finite type.

## References

* [Lan26c, Remark A.2]
-/

public section

open scoped Pointwise

namespace Module.CountablyGenerated

variable {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- A countably generated module is the union of an increasing sequence of finitely generated
submodules. -/
theorem exists_monotone_fg (h : CountablyGenerated R M) :
    ∃ F : ℕ → Submodule R M, Monotone F ∧ (∀ n, (F n).FG) ∧ ⨆ n, F n = ⊤ := by
  obtain ⟨s, hs, hspan⟩ := h
  obtain ⟨f, hf⟩ := (hs.insert 0).exists_eq_range (Set.insert_nonempty 0 s)
  refine ⟨fun n ↦ Submodule.span R (f '' Set.Iic n),
    fun _ _ h ↦ Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 h)),
    fun n ↦ Submodule.fg_span ((Set.finite_Iic n).image f), top_le_iff.1 ?_⟩
  rw [← hspan, Submodule.span_le]
  intro x hx
  obtain ⟨n, rfl⟩ : x ∈ Set.range f := hf ▸ Set.mem_insert_of_mem 0 hx
  exact Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨n, Set.self_mem_Iic, rfl⟩)

/-- A module which is the union of a sequence of finitely generated submodules is countably
generated. -/
theorem of_iSup_fg {F : ℕ → Submodule R M} (hF : ∀ n, (F n).FG) (h : ⨆ n, F n = ⊤) :
    CountablyGenerated R M := by
  choose s hs using hF
  exact ⟨⋃ n, s n, Set.countable_iUnion fun n ↦ (s n).countable_toSet, by
    rw [Submodule.span_iUnion]; simpa only [hs] using h⟩

/-- Over a Noetherian ring, a submodule of a countably generated module is countably generated. -/
theorem of_injective [IsNoetherianRing R] (h : CountablyGenerated R M) (f : N →ₗ[R] M)
    (hf : Function.Injective f) : CountablyGenerated R N := by
  obtain ⟨F, hF, hfg, hsup⟩ := h.exists_monotone_fg
  refine of_iSup_fg (F := fun n ↦ (F n).comap f) (fun n ↦ ?_) (eq_top_iff.2 fun x _ ↦ ?_)
  · have : Module.Finite R (F n) := Module.Finite.iff_fg.2 (hfg n)
    exact Module.Finite.iff_fg.1 (Module.Finite.of_injective
      (f.restrict fun _ hx ↦ hx : (F n).comap f →ₗ[R] F n) fun x y hxy ↦
        Subtype.ext (hf (congrArg Subtype.val hxy)))
  · obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed F hF.directed_le).1
      (hsup ▸ Submodule.mem_top : f x ∈ ⨆ n, F n)
    exact Submodule.mem_iSup_of_mem n hn

/-- An extension of countably generated modules is countably generated. -/
theorem of_exact {f : N →ₗ[R] M} {g : M →ₗ[R] P} (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (hN : CountablyGenerated R N) (hP : CountablyGenerated R P) :
    CountablyGenerated R M := by
  obtain ⟨s, hs, hs'⟩ := hN
  obtain ⟨t, ht, ht'⟩ := hP
  refine ⟨f '' s ∪ Function.surjInv hg '' t, (hs.image f).union (ht.image _),
    eq_top_iff.2 fun x _ ↦ ?_⟩
  let S := Submodule.span R (f '' s ∪ Function.surjInv hg '' t)
  have hf : LinearMap.range f ≤ S := by
    rw [LinearMap.range_eq_map, ← hs', Submodule.map_span]
    exact Submodule.span_mono Set.subset_union_left
  have hgS : S.map g = ⊤ := by
    rw [eq_top_iff, ← ht', Submodule.span_le]
    exact fun y hy ↦ ⟨_, Submodule.subset_span (.inr ⟨y, hy, rfl⟩), Function.surjInv_eq hg y⟩
  obtain ⟨y, hy, hxy⟩ : g x ∈ S.map g := hgS ▸ Submodule.mem_top
  obtain ⟨z, hz⟩ := (hfg (x - y)).1 (by rw [map_sub, hxy, sub_self])
  exact (sub_add_cancel x y) ▸ S.add_mem (hz ▸ hf ⟨z, rfl⟩) hy

/-- A countably generated module over an algebra `A` of finite type over `R` is countably generated
over `R`. -/
theorem of_finiteType (R A M : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (h : CountablyGenerated A M) : CountablyGenerated R M := by
  obtain ⟨s, hs, hs'⟩ := h
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType R A›
  let T : Set A := Set.range fun m : Fin n →₀ ℕ ↦ f (MvPolynomial.monomial m 1)
  have hT : Submodule.span R T = ⊤ := by
    have h : T = f.toLinearMap '' Set.range fun m : Fin n →₀ ℕ ↦ MvPolynomial.monomial m (1 : R) :=
      (Set.range_comp f.toLinearMap _).symm ▸ rfl
    rw [h, ← Submodule.map_span, ← MvPolynomial.coe_basisMonomials, Module.Basis.span_eq,
      Submodule.map_top, LinearMap.range_eq_top]
    exact hf
  refine ⟨T • s, (Set.countable_range _).image2 hs _, ?_⟩
  exact (Submodule.span_smul_of_span_eq_top hT s).trans (by rw [hs', Submodule.restrictScalars_top])

end Module.CountablyGenerated
