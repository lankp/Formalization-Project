/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/AssociatedPrime/Embedded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Spectrum.Prime.Module
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Support
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Embedded associated primes

## Main definitions

* `HasNoEmbeddedAssociatedPrimes`: every associated prime of `M` is minimal among the associated
  primes.

## Main results

* `hasNoEmbeddedAssociatedPrimes_quotient_annihilator`: if a finite module `M` over a Noetherian
  ring `R` has no embedded associated primes, then neither has the ring `R ⧸ Ann(M)`.

## References

* [Stacks Project, Tag 02M8](https://stacks.math.columbia.edu/tag/02M8)
-/

@[expose] public section

end

@[expose] public section

/-- `M` *has no embedded associated primes* iff every associated prime of `M` is
minimal among the associated primes of `M`: for all `𝔭, 𝔮 ∈ associatedPrimes R M`,
if `𝔮 ≤ 𝔭` then `𝔮 = 𝔭`. -/
@[ega "IV 3.2.2" "partial"]
def HasNoEmbeddedAssociatedPrimes
    (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ ⦃𝔭⦄, 𝔭 ∈ associatedPrimes R M → ∀ ⦃𝔮⦄, 𝔮 ∈ associatedPrimes R M → 𝔮 ≤ 𝔭 → 𝔮 = 𝔭

/-- The colon of `⊥` against the singleton `{f}`, for a tuple `f : ι → M`, is the infimum
over `i` of the colons of `⊥` against `{f i}`. -/
theorem bot_colon_singleton_pi_eq_inf {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {ι : Type*} [Fintype ι] (f : ι → M) :
    (⊥ : Submodule R (ι → M)).colon {f}
      = Finset.univ.inf (fun i => (⊥ : Submodule R M).colon {f i}) := by
  ext r
  simp [Submodule.mem_colon_singleton, Submodule.mem_finsetInf, funext_iff]

/-- **Sub-lemma A.** An associated prime of the finite product module `ι → M` is an
associated prime of `M`. -/
theorem IsAssociatedPrime.of_pi {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {ι : Type*} [Finite ι] {p : Ideal R}
    (h : IsAssociatedPrime p (ι → M)) : IsAssociatedPrime p M := by
  let := Fintype.ofFinite ι
  obtain ⟨hp, f, hf⟩ := h
  rw [bot_colon_singleton_pi_eq_inf] at hf
  obtain ⟨i, _, hi⟩ := hp.inf_le'.mp (hf ▸ Ideal.le_radical)
  refine ⟨hp, f i, le_antisymm ?_ ?_⟩
  · rw [hf]
    exact Ideal.radical_mono (Finset.inf_le (Finset.mem_univ i))
  · rw [← hp.radical]
    exact Ideal.radical_mono hi

-- This is the rho `restrict` helper_02m8, repaired to thread the `.radical` through the
-- contraction (the rho version forgot the `.radical`).
/-- **Sub-lemma B.** If `P` is an associated prime of `R ⧸ I` regarded as a module over
`R ⧸ I`, then its contraction `comap (algebraMap R (R ⧸ I)) P` is an associated prime of
`R ⧸ I` regarded as a module over `R`. -/
theorem IsAssociatedPrime.comap_algebraMap_quotient {R : Type*} [CommRing R] {I : Ideal R}
    {P : Ideal (R ⧸ I)} (h : IsAssociatedPrime P (R ⧸ I)) :
    IsAssociatedPrime (Ideal.comap (algebraMap R (R ⧸ I)) P) (R ⧸ I) := by
  obtain ⟨hPrime, x, hx⟩ := h
  refine ⟨Ideal.comap_isPrime _ P, x, ?_⟩
  rw [hx, Ideal.comap_radical]
  congr 1

/-- The kernel of `r ↦ r • s` for a generating family `s` of `M` is the annihilator of `M`. -/
theorem ker_toSpanSingleton_eq_annihilator {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} {s : Fin n → M} (hs : Submodule.span R (Set.range s) = ⊤) :
    LinearMap.ker (LinearMap.toSpanSingleton R (Fin n → M) s) = Module.annihilator R M := by
  ext r
  simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Module.mem_annihilator]
  refine ⟨fun h m ↦ ?_, fun h ↦ funext fun i ↦ by simpa using h (s i)⟩
  induction (hs ▸ Submodule.mem_top : m ∈ Submodule.span R (Set.range s)) using
    Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simpa using congrFun h i
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_comm, hx, smul_zero]

/-- **Theorem (Stacks Tag 02M8).** Let `R` be a Noetherian commutative ring and
`M` a finite `R`-module having no embedded associated primes. Let `I` be the
annihilator of `M`. Then `R ⧸ I`, viewed as a module over itself, has no embedded
associated primes (i.e. the ring `R ⧸ I` has no embedded primes, in the sense of
`HasNoEmbeddedAssociatedPrimes`). -/
@[stacks 02M8]
theorem hasNoEmbeddedAssociatedPrimes_quotient_annihilator
    (R M : Type*) [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : HasNoEmbeddedAssociatedPrimes R M) :
    HasNoEmbeddedAssociatedPrimes (R ⧸ Module.annihilator R M) (R ⧸ Module.annihilator R M) := by
  -- Build an injection `R ⧸ Module.annihilator R M ↪ (Fin n → M)`.
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let g : R →ₗ[R] (Fin n → M) := LinearMap.toSpanSingleton R (Fin n → M) s
  have hker : LinearMap.ker g = Module.annihilator R M := ker_toSpanSingleton_eq_annihilator hs
  -- The induced map on the quotient, and its injectivity.
  have hle : (Module.annihilator R M : Submodule R R) ≤ LinearMap.ker g := hker.ge
  set f : (R ⧸ Module.annihilator R M) →ₗ[R] (Fin n → M) :=
    Submodule.liftQ (Module.annihilator R M : Submodule R R) g hle
  have hfinj : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ g hle hker.le)
  -- From an associated prime of `R ⧸ I` (as `R`-module), get an associated prime of `M`.
  have key : ∀ p : Ideal R, IsAssociatedPrime p (R ⧸ Module.annihilator R M) →
      IsAssociatedPrime p M := fun _ hp ↦ (hp.map_of_injective f hfinj).of_pi
  -- Now assemble the main argument.
  intro P hP Q hQ hQP
  rw [AssociatedPrimes.mem_iff] at hP hQ
  -- Comap to `R`.
  exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    (hM (AssociatedPrimes.mem_iff.mpr (key _ hP.comap_algebraMap_quotient))
      (AssociatedPrimes.mem_iff.mpr (key _ hQ.comap_algebraMap_quotient))
      (Ideal.comap_mono hQP))

end
