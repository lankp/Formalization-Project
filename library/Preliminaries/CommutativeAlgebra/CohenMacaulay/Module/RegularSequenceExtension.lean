/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/Module/RegularSequenceExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohen–Macaulay modules

Let `R` be a Noetherian local ring and `M` a finite `R`-module.

## Main results

* `cm_exists_dimDrop_list`: for a nonzero Cohen–Macaulay module `M` with `dim Supp(M) = k` there are
  `k` elements of the maximal ideal that cut the dimension of the support to `0`.
* `isMaximalCohenMacaulay_self_of_isField`: a field is a maximal Cohen–Macaulay module over itself.
-/

@[expose] public section

open IsLocalRing RingTheory.Sequence

open scoped Pointwise in
/-- **Existence of a dimension-dropping regular element (system-of-parameters step).**
For a CM module `N` of positive support dimension `e`, there is `g ∈ m`, regular on `N`,
with `supportDim(QuotSMulTop g N) = e - 1`. The element is produced by prime avoidance
over the (finitely many) associated primes of `N`. -/
theorem exists_mem_maximalIdeal_dimDrop
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N] [Nontrivial N]
    (hCM : IsCohenMacaulay R N)
    (e : ℕ) (he : Module.supportDim R N = (e : WithBot ℕ∞)) (hpos : 1 ≤ e) :
    ∃ g ∈ maximalIdeal R, IsSMulRegular N g ∧
      Module.supportDim R (QuotSMulTop g N) = ((e - 1 : ℕ) : WithBot ℕ∞) := by
  have hne : ∀ p ∈ associatedPrimes R N, ¬ maximalIdeal R ≤ p := fun _ hp =>
    not_maximalIdeal_le_of_mem_associatedPrimes_of_isCohenMacaulay hCM he hpos hp
  have hne_min : ∀ p ∈ (Module.annihilator R N).minimalPrimes, ¬ maximalIdeal R ≤ p :=
    fun _ hp => not_maximalIdeal_le_of_mem_minimalPrimes_annihilator he hpos hp
  -- Prime avoidance over `Ass(N) ∪ minimalPrimes(Ann N)`: pick `g ∈ m` outside all of them.
  have hfin : (associatedPrimes R N).Finite := associatedPrimes.finite R N
  have hfinm : (Module.annihilator R N).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing R _
  set s : Finset (Ideal R) := hfin.toFinset ∪ hfinm.toFinset with hs
  have hmem_s : ∀ p, p ∈ s ↔ p ∈ associatedPrimes R N ∨ p ∈ (Module.annihilator R
      N).minimalPrimes := by
    intro p
    rw [hs, Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  have hprime_s : ∀ p ∈ s, p.IsPrime := by
    intro p hp
    rcases (hmem_s p).mp hp with h | h
    · exact h.isPrime
    · exact h.isPrime
  -- not contained in the union
  have hnsub : ¬ (maximalIdeal R : Set R) ⊆ ⋃ p ∈ (s : Set (Ideal R)), (p : Set R) := by
    rw [Ideal.subset_union_prime (maximalIdeal R) (maximalIdeal R)
      (fun p hp _ _ => hprime_s p hp)]
    rintro ⟨p, hps, hple⟩
    rcases (hmem_s p).mp hps with h | h
    · exact hne p h hple
    · exact hne_min p h hple
  -- extract the avoiding element
  rw [Set.not_subset] at hnsub
  obtain ⟨g, hgm, hgnotin⟩ := hnsub
  simp only [Set.mem_iUnion, not_exists, Finset.mem_coe] at hgnotin
  have hgm' : g ∈ maximalIdeal R := hgm
  -- `g` avoids all associated primes and all minimal primes of `Ann N`.
  have hgnotin_ass : ∀ p ∈ associatedPrimes R N, g ∉ p := fun p hp =>
    hgnotin p ((hmem_s p).mpr (Or.inl hp))
  have hgmin : ∀ p ∈ (Module.annihilator R N).minimalPrimes, g ∉ p := fun p hp =>
    hgnotin p ((hmem_s p).mpr (Or.inr hp))
  -- `g` is regular on `N`: it avoids every associated prime.
  have hgreg : IsSMulRegular N g := by
    have hkey := biUnion_associatedPrimes_eq_compl_regular R N
    by_contra hng
    have hmemc : g ∈ ({r | IsSMulRegular N r}ᶜ) := hng
    rw [← hkey] at hmemc
    simp only [Set.mem_iUnion] at hmemc
    obtain ⟨p, hp, hgp⟩ := hmemc
    exact hgnotin_ass p hp hgp
  -- The dimension drops by exactly one.
  refine ⟨g, hgm', hgreg, ?_⟩
  exact supportDim_quotSMulTop_eq_sub_one_of_le he hpos hgm'
    (supportDim_quotSMulTop_le_of_avoid_minimalPrimes g e he hpos hgmin)

/-- Quotienting by the empty list of elements does not change the module. -/
private theorem quotOfList_nil_nonempty_linearEquiv
    {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N] :
    Nonempty ((N ⧸ (Ideal.ofList ([] : List R) • (⊤ : Submodule R N))) ≃ₗ[R] N) := by
  rw [Ideal.ofList_nil, Submodule.bot_smul]
  exact ⟨Submodule.quotEquivOfEqBot ⊥ rfl⟩

open scoped Pointwise in
/-- **Inner extension lemma (system of parameters for a CM module).**
A CM module `N` of support dimension `k` admits a list `es` of length `k`, with entries in
`m`, cutting the support dimension all the way down to `0`. -/
theorem cm_exists_dimDrop_list
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (k : ℕ) :
    ∀ {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N] [Nontrivial N],
      IsCohenMacaulay R N → Module.supportDim R N = (k : WithBot ℕ∞) →
      ∃ es : List R, es.length = k ∧ (∀ g ∈ es, g ∈ maximalIdeal R) ∧
        Module.supportDim R (N ⧸ (Ideal.ofList es • (⊤ : Submodule R N))) = (0 : WithBot ℕ∞) := by
  induction k with
  | zero =>
    intro N _ _ _ _ hCM hdim
    refine ⟨[], rfl, by simp, ?_⟩
    obtain ⟨heq⟩ := quotOfList_nil_nonempty_linearEquiv (R := R) (N := N)
    rw [Module.supportDim_eq_of_equiv heq, hdim]; simp
  | succ k ih =>
    intro N _ _ _ _ hCM hdim
    have hpos : 1 ≤ k + 1 := by omega
    have he : Module.supportDim R N = ((k + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hdim
    obtain ⟨g, hgm, hgreg, hgdrop⟩ :=
      exists_mem_maximalIdeal_dimDrop hCM (k + 1) he hpos
    have hgdrop' : Module.supportDim R (QuotSMulTop g N) = (k : WithBot ℕ∞) := by
      rw [hgdrop]; norm_num
    have : Nontrivial (QuotSMulTop g N) :=
      nontrivial_quotSMulTop_of_mem_maximalIdeal N hgm
    have hCMQ : IsCohenMacaulay R (QuotSMulTop g N) :=
      cohenMacaulay_quotSMulTop_of_dimDrop hCM (k + 1) he hpos g hgm hgdrop
    obtain ⟨es', hlen', hmem', hdrop'⟩ := ih hCMQ hgdrop'
    refine ⟨g :: es', by simp [hlen'], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact h ▸ hgm
      · exact hmem' x h
    · rw [← quotOfList_cons_supportDim_eq g es']
      exact hdrop'

-- Main Statement(s)

end

@[expose] public section

open IsLocalRing RingTheory.Sequence

add_to_stacks 00N3 "the definition of a Cohen-Macaulay module" IsCohenMacaulayModule

section Local

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- A finite nonzero module over a Noetherian local ring has support dimension a natural number:
it is not `⊥` because the module is nonzero, and not `⊤` because it is bounded by
`ringKrullDim R`, which is finite. -/
theorem exists_supportDim_eq_natCast (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] :
    ∃ e : ℕ, Module.supportDim R M = ((e : ℕ∞) : WithBot ℕ∞) := by
  have hbot : Module.supportDim R M ≠ ⊥ := Module.supportDim_ne_bot_of_nontrivial R M
  have htop : Module.supportDim R M ≠ ⊤ := by
    intro h
    exact ringKrullDim_ne_top (R := R)
      (top_le_iff.mp (h ▸ Module.supportDim_le_ringKrullDim R M))
  obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.mp hbot
  rw [← hx] at htop ⊢
  have hxtop : x ≠ ⊤ := by intro h; exact htop (by rw [h]; rfl)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hxtop
  exact ⟨n, by rw [← hn]⟩

end Local

end

@[expose] public section

/-- A field is a maximal Cohen-Macaulay module over itself: its maximal ideal is `⊥`, so both
the depth and the Krull dimension are `0`. -/
theorem isMaximalCohenMacaulay_self_of_isField (A : Type*) [CommRing A] [IsLocalRing A]
    (h : IsField A) : Module.IsMaximalCohenMacaulay A A := by
  rw [Module.IsMaximalCohenMacaulay, IsLocalRing.isField_iff_maximalIdeal_eq.mp h,
    Module.depth_bot_eq_zero A, ringKrullDim_eq_zero_of_isField h]
  rfl

end
