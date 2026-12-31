/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/Support.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Ideal
public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.CommutativeAlgebra.Jacobson.Ideal
public import Preliminaries.CommutativeAlgebra.Module.LocalizedModule.Submodule

/-!
# Generation after inverting one element

Let `S` be a submonoid of `R`, `I` an ideal and `M` a finite `R`-module. If a set generates
`S⁻¹(M/IM)`, then it generates `M_f` for some `f ∈ S + I`. The case `I = 0` is proved first, with
the vanishing of `M_f` if `S⁻¹M = 0`.
-/

@[expose] public section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An element of the annihilator of `M` annihilates every element of `M`. -/
lemma smul_eq_zero_of_mem_annihilator {r : R} (h : r ∈ Module.annihilator R M) (m : M) :
    r • m = 0 := Module.mem_annihilator.1 h m

/-- If `M` is finite and `S⁻¹M = 0`, then `M_f = 0` for some `f ∈ S`. -/
theorem LocalizedModule.exists_mem_subsingleton_away (S : Submonoid R) [Module.Finite R M]
    (h : Subsingleton (LocalizedModule S M)) :
    ∃ f ∈ S, Subsingleton (LocalizedModule.Away f M) := by
  obtain ⟨s, hs⟩ := ‹Module.Finite R M›
  rw [IsLocalizedModule.subsingleton_iff S (LocalizedModule.mkLinearMap S M)] at h
  choose r hrS hr0 using h
  refine ⟨s.prod r, S.prod_mem fun m _ ↦ hrS _, (IsLocalizedModule.subsingleton_iff
    (Submonoid.powers (s.prod r)) (LocalizedModule.mkLinearMap _ M)).2 fun m ↦
    ⟨_, Submonoid.mem_powers _, smul_eq_zero_of_mem_annihilator ?_ m⟩⟩
  rw [← Submodule.annihilator_top, ← hs]
  refine Submodule.mem_annihilator_span _ _|>.2 fun ⟨n, hn⟩ ↦ ?_
  rw [(Finset.dvd_prod_of_mem r hn).choose_spec, mul_comm, mul_smul, hr0, smul_zero]

/-! ### Modules that are not finite -/

/-- A localization of `M ⧸ N` vanishes if and only if every element of `M` is carried into `N` by an
element of the submonoid. -/
theorem Submodule.subsingleton_iff_forall_exists_smul_mem {Q : Type*} [AddCommGroup Q]
    [Module R Q] (p : Submonoid R) (N : Submodule R M) (g : (M ⧸ N) →ₗ[R] Q)
    [IsLocalizedModule p g] :
    Subsingleton Q ↔ ∀ m : M, ∃ t : p, (t : R) • m ∈ N := by
  rw [IsLocalizedModule.subsingleton_iff p g, (Submodule.Quotient.mk_surjective N).forall]
  simp [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

/-- If every element of a finite module `M` is carried into `span R s` by an element of `S`, then
`s` generates `M_f` for some `f ∈ S`. -/
theorem Submodule.exists_mem_and_span_image_eq_top (S : Submonoid R) [Module.Finite R M]
    (s : Set M) (h : ∀ m : M, ∃ t : S, (t : R) • m ∈ Submodule.span R s) :
    ∃ f ∈ S, ∀ {Rf Mf : Type*} [CommRing Rf] [Algebra R Rf]
      [IsLocalization (Submonoid.powers f) Rf] [AddCommGroup Mf] [Module R Mf] [Module Rf Mf]
      [IsScalarTower R Rf Mf] (g : M →ₗ[R] Mf) [IsLocalizedModule (Submonoid.powers f) g],
      Submodule.span Rf (g '' s) = ⊤ := by
  have hsub : Subsingleton (LocalizedModule S (M ⧸ Submodule.span R s)) :=
    (Submodule.subsingleton_iff_forall_exists_smul_mem S _ (LocalizedModule.mkLinearMap S _)).2 h
  obtain ⟨f, hfS, hf⟩ := LocalizedModule.exists_mem_subsingleton_away S hsub
  refine ⟨f, hfS, fun {Rf Mf} _ _ _ _ _ _ _ g _ ↦ ?_⟩
  rw [Submodule.span_image_eq_top_iff Rf (Submonoid.powers f) g]
  exact (Submodule.subsingleton_iff_forall_exists_smul_mem (Submonoid.powers f) _
    (LocalizedModule.mkLinearMap _ _)).1 hf
