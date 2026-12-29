/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.MinimalPrimes
import Mathlib.Tactic.ReduceModChar
import Mathlib.RingTheory.WittVector.IsPoly

public import Mathlib.RingTheory.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.MoreOnAlgebra.Equidimensional.FlatLocal
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support

/-!
# Dimension theory of Cohen–Macaulay modules

Let `(R, 𝔪)` be a Noetherian local ring and `M` a finite `R`-module.

## Main results

* `Module.depth_eq_supportDim_iff_quotSMulTop`: for a nonzerodivisor `x ∈ 𝔪` on `M`, `M` is
  Cohen–Macaulay if and only if `M ⧸ xM` is.
* `Module.ringKrullDim_quotient_eq_supportDim_and_minimal_support_of_mem_associatedPrimes`: every
  associated prime `𝔭` of a Cohen–Macaulay module `M` is minimal in `Supp(M)`, and
  `dim(R ⧸ 𝔭) = dim Supp(M)`.
* `Module.IsMaximalCohenMacaulay.length_eq_ringKrullDim_of_support_eq_univ`: if `R` has a
  Cohen–Macaulay module of full support and dimension `dim R`, every maximal chain of primes of `R`
  has length `dim R`.
* `Module.IsMaximalCohenMacaulay.ringKrullDim_eq_height_add_ringKrullDim_quotient_of_support_eq_univ`:
  under the same hypothesis, `dim R = ht(𝔭) + dim(R ⧸ 𝔭)` for every prime `𝔭`.
* `Module.IsMaximalCohenMacaulay.ringKrullDim_eq_height_add_ringKrullDim_quotient`: the same for a
  Cohen–Macaulay ring `R`.

## References

* [Stacks Project, Tag 00NA](https://stacks.math.columbia.edu/tag/00NA)
* [Stacks Project, Tag 0AAE](https://stacks.math.columbia.edu/tag/0AAE)
* [Stacks Project, Tag 0AAF](https://stacks.math.columbia.edu/tag/0AAF)
* [Stacks Project, Tag 0BUS](https://stacks.math.columbia.edu/tag/0BUS)
* [Stacks Project, Tag 0C6G](https://stacks.math.columbia.edu/tag/0C6G)
* [EGA, Chapter 0, Proposition 16.5.4]
-/

@[expose] public section

end

@[expose] public section

namespace DCAG.CohenMacaulay.QuotientByRegular

/-- **Stacks 0C6G.** Let `R` be a Noetherian local ring with maximal ideal `𝔪`, let `M` be a
finite `R`-module and let `x ∈ 𝔪` be a nonzerodivisor on `M`. Then `M` is Cohen-Macaulay if and
only if `M/xM` is, Cohen-Macaulayness of a module `N` being the equality
`depth_𝔪(N) = dim Supp(N)` — the definiens of `Module.IsCohenMacaulayAtMaximalIdeal R N`
(Definition 00N3), written out so that each side is what Stacks 0BUS assumes. -/
@[stacks 0C6G "Cohen-Macaulayness is written out as the equation `depth_𝔪(N) = dim Supp(N)` \
  that Definition 00N3 is, rather than as the predicate, so that each side is verbatim the \
  hypothesis of DCAG 0BUS; the two differ by unfolding a definition. It is not spelled as \
  the existence of an `M`-regular sequence of length `dim Supp(M)`, which needs DCAG \
  090R(2) to be the same condition."]
public theorem _root_.Module.depth_eq_supportDim_iff_quotSMulTop {R : Type*} [CommRing R]
    [IsNoetherianRing R]
    [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] {x : R}
    (hx : x ∈ IsLocalRing.maximalIdeal R) (hreg : IsSMulRegular M x) :
    (Module.depth R (IsLocalRing.maximalIdeal R) M : WithBot ℕ∞) = Module.supportDim R M ↔
      (Module.depth R (IsLocalRing.maximalIdeal R) (QuotSMulTop x M) : WithBot ℕ∞) =
        Module.supportDim R (QuotSMulTop x M) := by
  have hdepth : Module.depth R (IsLocalRing.maximalIdeal R) (QuotSMulTop x M) + 1 =
      Module.depth R (IsLocalRing.maximalIdeal R) M :=
    (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append
      (IsLocalRing.maximalIdeal R) M).1 x hx hreg
  have hdim : Module.supportDim R (QuotSMulTop x M) + 1 = Module.supportDim R M :=
    Module.supportDim_quotSMulTop_succ_eq_supportDim hreg hx
  rw [← hdepth, ← hdim, WithBot.coe_add, WithBot.coe_one, ENat.WithBot.add_one_cancel]

end DCAG.CohenMacaulay.QuotientByRegular

end

@[expose] public section

namespace Module

end Module

end

@[expose] public section

namespace DCAG.CohenMacaulay.MinimalAssociated

section Preorder

variable {α : Type*} [Preorder α] {s : Set α} {a : α}

/-- An element of `s` at which the coheight is maximal over `s`, and finite, is a minimal element
of `s`: an element of `s` strictly below it would have strictly larger coheight. -/
private theorem minimal_of_forall_coheight_le (ha : a ∈ s) (hfin : Order.coheight a < ⊤)
    (hmax : ∀ b ∈ s, Order.coheight b ≤ Order.coheight a) : Minimal (· ∈ s) a := by
  refine ⟨ha, fun b hb hba ↦ ?_⟩
  by_contra hab
  exact absurd (hmax b hb) (Order.coheight_strictAnti (lt_of_le_not_ge hba hab) hfin).not_ge

end Preorder

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Stacks 0586**: an associated prime of `M` lies in the support of `M`. No hypothesis on `R`
or on `M` is needed, since an associated prime is the radical of the annihilator of an element. -/
private theorem mem_support_of_mem_associatedPrimes {p : PrimeSpectrum R}
    (hp : p.asIdeal ∈ associatedPrimes R M) : p ∈ Module.support R M := by
  obtain ⟨-, x, hx⟩ := hp
  refine Module.mem_support_iff_exists_annihilator.mpr ⟨x, ?_⟩
  rw [hx, ← Submodule.bot_colon']
  exact Ideal.le_radical

/-- A point of `Supp(M)` has coheight at most `dim Supp(M)`: the primes above it all lie in the
support, since the support is stable under specialization. -/
private theorem coheight_le_supportDim {p : PrimeSpectrum R} (hp : p ∈ Module.support R M) :
    (Order.coheight p : WithBot ℕ∞) ≤ Module.supportDim R M := by
  rw [Module.supportDim, Order.coheight_eq_krullDim_Ici]
  exact Order.krullDim_le_of_strictMono
    (fun q ↦ (⟨q.1, Module.mem_support_mono q.2 hp⟩ : Module.support R M)) fun _ _ h ↦ h

end CommRing

/-- **Stacks 0BUS**.
Let `R` be a Noetherian local ring and let `M` be a finite Cohen-Macaulay `R`-module, that is,
one whose depth along the maximal ideal equals the dimension of its support. If `𝔭` is an
associated prime of `M`, then `dim(R/𝔭) = dim Supp(M)` and `𝔭` is a minimal point of `Supp(M)`.

In particular `M` has no embedded associated primes: since `Ass(M) ⊆ Supp(M)`, a prime minimal in
`Supp(M)` is minimal in `Ass(M)`. -/
@[stacks 0BUS "Cohen-Macaulayness is spelled out as `depth_𝔪(M) = dim Supp(M)`, the definition \
  DCAG 00N8 unfolds to, there being no predicate for it in this library yet.",
  ega "0 16.5.4",
  ega "IV 15.4.1" "local form",
  ega "IV 7.2.1.1" "more general"]
public theorem
    _root_.Module.ringKrullDim_quotient_eq_supportDim_and_minimal_support_of_mem_associatedPrimes
      {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hCM : (Module.depth R (IsLocalRing.maximalIdeal R) M : WithBot ℕ∞) = Module.supportDim R M)
    {p : PrimeSpectrum R} (hp : p.asIdeal ∈ associatedPrimes R M) :
    ringKrullDim (R ⧸ p.asIdeal) = Module.supportDim R M ∧
      Minimal (· ∈ Module.support R M) p := by
  have hpS : p ∈ Module.support R M := mem_support_of_mem_associatedPrimes hp
  have hcoh : (Order.coheight p : WithBot ℕ∞) = Module.supportDim R M :=
    le_antisymm (coheight_le_supportDim hpS) <| by
      rw [← hCM, coheight_eq_ringKrullDim_quotient]
      exact Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes hp
  refine ⟨(coheight_eq_ringKrullDim_quotient p).symm.trans hcoh,
    minimal_of_forall_coheight_le hpS (Order.coheight_lt_top p) fun q hq ↦ ?_⟩
  exact WithBot.coe_le_coe.mp ((coheight_le_supportDim hq).trans_eq hcoh.symm)

end DCAG.CohenMacaulay.MinimalAssociated

end

namespace Module

end Module

namespace DCAG.CohenMacaulay.ChainsFullSupport

open Ideal IsLocalRing Module PrimeSpectrum

/-- **Prime avoidance.** An ideal that is contained in none of finitely many prime ideals
contains an element lying in none of them. -/
private theorem exists_mem_notMem_of_finite_of_forall_not_le {R : Type*} [CommRing R]
    {I : Ideal R} {S : Set (Ideal R)} (hfin : S.Finite) (hprime : ∀ q ∈ S, q.IsPrime)
    (hle : ∀ q ∈ S, ¬ I ≤ q) : ∃ x ∈ I, ∀ q ∈ S, x ∉ q := by
  by_contra hcon
  push Not at hcon
  have hsub : (I : Set R) ⊆ ⋃ q ∈ (hfin.toFinset : Set (Ideal R)), (q : Set R) := by
    intro y hy
    obtain ⟨q, hq, hyq⟩ := hcon y hy
    exact Set.mem_biUnion (by simpa using hq) hyq
  obtain ⟨q, hq, hqle⟩ := (Ideal.subset_union_prime ⊤ ⊤
    (fun i hi _ _ => hprime i (by simpa using hi))).mp hsub
  exact hle q (by simpa using hq) hqle

/-- Over a Noetherian ring, an element is a nonzerodivisor on a module exactly when it lies in no
associated prime of that module: the elementwise form of
`biUnion_associatedPrimes_eq_compl_regular`. -/
@[sga "2 III 2.1" "(ii) ⇔ (iv)"]
private theorem isSMulRegular_iff_forall_notMem_associatedPrimes {R : Type*} [CommRing R]
    [IsNoetherianRing R] {N : Type*} [AddCommGroup N] [Module R N] {x : R} :
    IsSMulRegular N x ↔ ∀ p ∈ associatedPrimes R N, x ∉ p := by
  have h : (∃ p ∈ associatedPrimes R N, x ∈ p) ↔ ¬ IsSMulRegular N x := by
    simpa using Set.ext_iff.mp (biUnion_associatedPrimes_eq_compl_regular R N) x
  rw [← not_iff_not, ← h]
  simp

/-- A minimal point of the support of a finite module over a Noetherian ring is an associated
prime, by Stacks 02CE. -/
private theorem mem_associatedPrimes_of_minimal_support {R : Type*} [CommRing R]
    [IsNoetherianRing R] {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N]
    {p : PrimeSpectrum R} (hp : Minimal (· ∈ Module.support R N) p) :
    p.asIdeal ∈ associatedPrimes R N := by
  have hp' : p ∈ {q : PrimeSpectrum R | Minimal (· ∈ Module.support R N) q} := hp
  rw [Module.setOf_minimal_support_eq_setOf_minimal_associatedPrimes] at hp'
  exact hp'.1

/-- If `𝔭 ⋖ 𝔮` and `x` lies in `𝔮` but not in `𝔭`, then `𝔮` is a minimal prime over `𝔭 + (x)`:
a prime `𝔯` with `𝔭 + (x) ≤ 𝔯 ≤ 𝔮` is not `𝔭`, since it contains `x`, hence is `𝔮` by the
covering relation. -/
private theorem mem_minimalPrimes_sup_span_singleton_of_covBy {R : Type*} [CommRing R]
    {p q : PrimeSpectrum R} (hpq : p ⋖ q) {x : R} (hxq : x ∈ q.asIdeal) (hxp : x ∉ p.asIdeal) :
    q.asIdeal ∈ (p.asIdeal + Ideal.span {x}).minimalPrimes := by
  refine ⟨⟨q.isPrime, sup_le ((asIdeal_le_asIdeal _ _).mpr hpq.le)
    (Ideal.span_le.mpr (by simpa using hxq))⟩, fun r hr hrq => ?_⟩
  have hxr : x ∈ r := hr.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x))
  have hlt : p < (⟨r, hr.1⟩ : PrimeSpectrum R) :=
    lt_of_le_of_ne ((asIdeal_le_asIdeal _ _).mp (le_sup_left.trans hr.2))
      fun h => hxp (h ▸ hxr)
  exact le_of_eq (congrArg PrimeSpectrum.asIdeal
    (eq_of_le_of_not_lt ((asIdeal_le_asIdeal _ _).mp hrq) (hpq.2 hlt)).symm)

/-- The support of `N/xᵏN` does not depend on the exponent `k ≥ 1`, both `V(xᵏ)` and `V(x)`
being the vanishing locus of the same radical. -/
private theorem support_quotSMulTop_pow {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N]
    [Module R N] [Module.Finite R N] (x : R) {k : ℕ} (hk : 0 < k) :
    Module.support R (QuotSMulTop (x ^ k) N) = Module.support R (QuotSMulTop x N) := by
  rw [Module.support_quotSMulTop, Module.support_quotSMulTop, zeroLocus_singleton_pow x k hk]

/-- A module over a local ring whose support has a minimal point that is also a maximal point of
`Spec(R)` has that point for its whole support, so `dim Supp(N) = 0`. This is the base case of
Stacks 0AAE: a chain of length `0` has its head equal to its last. -/
private theorem supportDim_eq_zero_of_minimal_of_isMax {R : Type*} [CommRing R] [IsLocalRing R]
    {N : Type*} [AddCommGroup N] [Module R N] {p : PrimeSpectrum R}
    (hmin : Minimal (· ∈ Module.support R N) p) (hmax : IsMax p) :
    Module.supportDim R N = 0 := by
  have key : ∀ c : Module.support R N, c = ⟨p, hmin.1⟩ := fun c =>
    Subtype.ext (le_antisymm (hmax.isTop c.1) (hmin.2 c.2 (hmax.isTop c.1)))
  have : Nonempty (Module.support R N) := ⟨⟨p, hmin.1⟩⟩
  have : Subsingleton (Module.support R N) := ⟨fun a b => by rw [key a, key b]⟩
  exact Order.krullDim_eq_zero (α := Module.support R N)

/-- **The induction step of Stacks 0AAE.** Let `N` be a finite Cohen–Macaulay module over a
Noetherian local ring `(R, 𝔪)`, that is `depth_𝔪(N) = dim Supp(N)`, and let `𝔭 ⋖ 𝔮` be a
covering pair of primes whose foot `𝔭` is a minimal point of `Supp(N)`. Then there is a
nonzerodivisor `x ∈ 𝔪` on `N` for which `𝔮` is a minimal point of `Supp(N/xN)`.

So `N/xN` is a finite Cohen–Macaulay module (Stacks 0C6G) for which `𝔮` plays the role `𝔭` played
for `N`, while `dim Supp(N/xN) + 1 = dim Supp(N)`: this is what lets the chain
`𝔭₀ ⋖ 𝔭₁ ⋖ ⋯ ⋖ 𝔭ₙ` be shortened at the head. -/
private theorem exists_isSMulRegular_minimal_support_quotSMulTop {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N]
    (hCM : (Module.depth R (maximalIdeal R) N : WithBot ℕ∞) = Module.supportDim R N)
    {p q : PrimeSpectrum R} (hpq : p ⋖ q) (hp : Minimal (· ∈ Module.support R N) p) :
    ∃ x ∈ maximalIdeal R, IsSMulRegular N x ∧
      Minimal (· ∈ Module.support R (QuotSMulTop x N)) q := by
  -- Every associated prime of `N` is a minimal point of `Supp(N)` (Stacks 0BUS), so none of them
  -- contains `𝔮`, which lies strictly above the minimal point `𝔭`.
  have hnotle : ∀ r ∈ associatedPrimes R N, ¬ q.asIdeal ≤ r := by
    intro r hr hle
    have hrmin : Minimal (· ∈ Module.support R N) (⟨r, hr.isPrime⟩ : PrimeSpectrum R) :=
      (Module.ringKrullDim_quotient_eq_supportDim_and_minimal_support_of_mem_associatedPrimes
        hCM hr).2
    have hlt : p < (⟨r, hr.isPrime⟩ : PrimeSpectrum R) :=
      hpq.lt.trans_le ((asIdeal_le_asIdeal _ _).mp hle)
    exact absurd (hrmin.2 hp.1 hlt.le) (not_le_of_gt hlt)
  -- Prime avoidance over the finitely many associated primes produces the nonzerodivisor.
  obtain ⟨x, hxq, hxass⟩ := exists_mem_notMem_of_finite_of_forall_not_le
    (associatedPrimes.finite R N) (fun r hr => hr.isPrime) hnotle
  have hxm : x ∈ maximalIdeal R := le_maximalIdeal q.isPrime.ne_top hxq
  have hreg : IsSMulRegular N x := isSMulRegular_iff_forall_notMem_associatedPrimes.mpr hxass
  refine ⟨x, hxm, hreg, ?_⟩
  -- `𝔭 ∈ Ass(N)` by Stacks 02CE, so `𝔮` is a minimal prime over `𝔭 + (x)` and hence, for some
  -- `k ≥ 1`, an associated prime of the Cohen–Macaulay module `N/xᵏN`; apply Stacks 0BUS to it.
  have hpass : p.asIdeal ∈ associatedPrimes R N := mem_associatedPrimes_of_minimal_support hp
  obtain ⟨k, hk, hqass⟩ := exists_mem_associatedPrimes_quotSMulTop_pow_of_mem_minimalPrimes x
    hpass (mem_minimalPrimes_sup_span_singleton_of_covBy hpq hxq (hxass _ hpass))
  rw [← support_quotSMulTop_pow (N := N) x hk]
  exact (Module.ringKrullDim_quotient_eq_supportDim_and_minimal_support_of_mem_associatedPrimes
    ((Module.depth_eq_supportDim_iff_quotSMulTop (Ideal.pow_mem_of_mem _ hxm k hk)
      (hreg.pow k)).mp hCM) hqass).2

/-- **The induction of Stacks 0AAE, over a fixed ring.** Let `R` be a Noetherian local ring and
`N` a finite Cohen–Macaulay `R`-module, i.e. `depth_𝔪(N) = dim Supp(N)`. Any chain of primes
whose steps are covering pairs, whose head is a minimal point of `Supp(N)` and whose last is a
maximal point of `Spec(R)`, has length `dim Supp(N)`.

Stacks 0AAE is the case `Supp(N) = Spec(R)`. Passing to `N/xN` for a suitable `x` keeps the ring
fixed, which is why the induction is on the length of the chain rather than on `dim(R)`. -/
private theorem length_eq_supportDim {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (n : ℕ) :
    ∀ (N : Type*) [AddCommGroup N] [Module R N] [Module.Finite R N],
      (Module.depth R (maximalIdeal R) N : WithBot ℕ∞) = Module.supportDim R N →
      ∀ s : RelSeries {(p, q) : PrimeSpectrum R × PrimeSpectrum R | p ⋖ q},
        s.length = n → Minimal (· ∈ Module.support R N) s.head → IsMax s.last →
        (n : WithBot ℕ∞) = Module.supportDim R N := by
  induction n with
  | zero =>
    intro N _ _ _ _ s hlen hmin hmax
    have hhl : s.head = s.last := by
      have : (0 : Fin (s.length + 1)) = Fin.last s.length := by ext; simp [hlen]
      simpa [RelSeries.head, RelSeries.last] using congrArg s this
    simpa using (supportDim_eq_zero_of_minimal_of_isMax hmin (hhl ▸ hmax)).symm
  | succ m ih =>
    intro N _ _ _ hCM s hlen hmin hmax
    have hlen0 : s.length ≠ 0 := by omega
    have hcov : s.head ⋖ (s.tail hlen0).head := s.step ⟨0, Nat.zero_lt_of_ne_zero hlen0⟩
    obtain ⟨x, hxm, hreg, hminq⟩ :=
      exists_isSMulRegular_minimal_support_quotSMulTop hCM hcov hmin
    have hd : Module.supportDim R (QuotSMulTop x N) + 1 = Module.supportDim R N :=
      Module.supportDim_quotSMulTop_succ_eq_supportDim hreg hxm
    rw [← ih (QuotSMulTop x N) ((Module.depth_eq_supportDim_iff_quotSMulTop hxm hreg).mp hCM)
      (s.tail hlen0) (by rw [RelSeries.tail_length]; omega) hminq
      (by rw [RelSeries.last_tail]; exact hmax)] at hd
    push_cast
    exact hd

/-- **Maximal chains of primes in a local ring with a Cohen–Macaulay module of full support.**
Let `R` be a Noetherian local ring and let `M` be a finite `R`-module which is Cohen–Macaulay
with `Supp(M) = Spec(R)`, that is `depth_𝔪(M) = dim(R)` and `Supp(M) = Spec(R)`. Then every
maximal chain of primes of `R` — one whose steps are covering pairs `𝔭_i ⋖ 𝔭_{i + 1}`, starting
at a minimal prime and ending at a maximal ideal — has length `dim(R)`. -/
@[stacks 0AAE "The source's `M` Cohen-Macaulay with `Spec(R) = Supp(M)` is the conjunction of
`Module.IsMaximalCohenMacaulay R M` (Definition 00NF, i.e. `depth_𝔪(M) = dim R`) and
`Module.support R M = Set.univ`, the two being equivalent to it as the source itself remarks; a
maximal chain of primes is a `RelSeries` for the covering relation `⋖` on `PrimeSpectrum R` whose
head is minimal and whose last is maximal.",
  ega "IV 15.4.1" "special case"]
public theorem _root_.Module.IsMaximalCohenMacaulay.length_eq_ringKrullDim_of_support_eq_univ
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M] (hM : Module.IsMaximalCohenMacaulay R M)
    (hsupp : Module.support R M = Set.univ)
    (s : RelSeries {(p, q) : PrimeSpectrum R × PrimeSpectrum R | p ⋖ q})
    (hmin : IsMin s.head) (hmax : IsMax s.last) :
    (s.length : WithBot ℕ∞) = ringKrullDim R := by
  have hdim : Module.supportDim R M = ringKrullDim R :=
    Module.supportDim_eq_ringKrullDim_of_support_eq_univ hsupp
  refine (length_eq_supportDim s.length M (hM.trans hdim.symm) s rfl ?_ hmax).trans hdim
  exact ⟨hsupp ▸ Set.mem_univ _, fun {b} _ hb => hmin hb⟩

end DCAG.CohenMacaulay.ChainsFullSupport

namespace DCAG.CohenMacaulay.SupportDimFormula

open Order

section WellFounded

/-- An order with chains of bounded length has no infinite descending chain. -/
private lemma wellFoundedLT_of_finiteDimensionalOrder (α : Type*) [Preorder α]
    [FiniteDimensionalOrder α] : WellFoundedLT α :=
  SetRel.IsWellFounded.of_finiteDimensional {(a, b) : α × α | a < b}

/-- An order with chains of bounded length has no infinite ascending chain. -/
private lemma wellFoundedGT_of_finiteDimensionalOrder (α : Type*) [Preorder α]
    [FiniteDimensionalOrder α] : WellFoundedGT α :=
  SetRel.IsWellFounded.inv_of_finiteDimensional {(a, b) : α × α | a < b}

end WellFounded

section MaximalChains

variable {α : Type*} [PartialOrder α] [WellFoundedLT α] [WellFoundedGT α]

/-- An element of finite height `n` is the top of a chain of `n` covering pairs starting at a
minimal element: a chain of length `n` ending at `x` can be refined to one of covering pairs
with the same ends, and neither the refinement nor an extension below its head can be longer
than `height x`. -/
private lemma exists_relSeries_covBy_and_isMin_head (x : α) {n : ℕ} (hn : height x = n) :
    ∃ s : RelSeries {(a, b) : α × α | a ⋖ b}, s.last = x ∧ IsMin s.head ∧ s.length = n := by
  obtain ⟨l, hlast, hlen⟩ := exists_series_of_height_eq_coe x hn
  obtain ⟨t, i, hti, -, hi₁⟩ := l.exists_relSeries_covBy
  have hlt : {(a, b) : α × α | a ⋖ b} ≤ {(a, b) : α × α | a < b} := by
    rintro ⟨a, b⟩ hab; exact hab.lt
  have hlastt : t.last = x := by
    have h := congr_fun hti (Fin.last _)
    rw [Function.comp_apply, hi₁] at h
    exact h.trans hlast
  have hlen₁ : n ≤ t.length := by simpa [hlen] using Fintype.card_le_of_embedding i
  -- any chain of the strict order ending at `x` has length at most `height x = n`
  have hle : ∀ u : RelSeries {(a, b) : α × α | a < b}, u.last = x → u.length ≤ n := fun u hu ↦ by
    exact_mod_cast hn ▸ hu ▸ length_le_height_last (p := u)
  refine ⟨t, hlastt, ?_, le_antisymm (hle (t.ofLE hlt) hlastt) hlen₁⟩
  by_contra hmin
  obtain ⟨y, hy⟩ := not_isMin_iff.mp hmin
  have hy' : (y, (t.ofLE hlt).head) ∈ {(a, b) : α × α | a < b} := hy
  have := hle ((t.ofLE hlt).cons y hy') ((RelSeries.last_cons ..).trans hlastt)
  rw [RelSeries.cons_length] at this
  exact Nat.not_succ_le_self _ (this.trans hlen₁)

/-- An element of finite coheight `n` is the bottom of a chain of `n` covering pairs ending at a
maximal element. This is `exists_relSeries_covBy_and_isMin_head` in the order dual. -/
private lemma exists_relSeries_covBy_and_isMax_last (x : α) {n : ℕ} (hn : coheight x = n) :
    ∃ s : RelSeries {(a, b) : α × α | a ⋖ b}, s.head = x ∧ IsMax s.last ∧ s.length = n := by
  obtain ⟨t, hlast, hmin, hlen⟩ :=
    exists_relSeries_covBy_and_isMin_head (α := αᵒᵈ) (OrderDual.toDual x) hn
  refine ⟨t.reverse.map ⟨OrderDual.ofDual, fun h ↦ ofDual_covBy_ofDual_iff.mpr h⟩, ?_, ?_, ?_⟩
  · simp only [RelSeries.head_map, RelSeries.head_reverse]
    exact hlast
  · simp only [RelSeries.last_map, RelSeries.last_reverse]
    exact hmin
  · simpa using hlen

/-- An element of finite height and coheight lies on a maximal chain — a chain of covering pairs
from a minimal to a maximal element — of length `height x + coheight x`. -/
private lemma exists_relSeries_covBy_and_isMin_head_and_isMax_last (x : α) {m n : ℕ}
    (hm : height x = m) (hn : coheight x = n) :
    ∃ s : RelSeries {(a, b) : α × α | a ⋖ b}, IsMin s.head ∧ IsMax s.last ∧ s.length = m + n := by
  obtain ⟨t, htlast, htmin, htlen⟩ := exists_relSeries_covBy_and_isMin_head x hm
  obtain ⟨u, uhead, umax, ulen⟩ := exists_relSeries_covBy_and_isMax_last x hn
  refine ⟨t.smash u (htlast.trans uhead.symm), ?_, ?_, ?_⟩
  · rwa [RelSeries.head_smash]
  · rwa [RelSeries.last_smash]
  · rw [RelSeries.smash_length, htlen, ulen]

end MaximalChains

/-- **The dimension formula in a local ring with a Cohen–Macaulay module of full support.** Let
`R` be a Noetherian local ring and let `M` be a finite `R`-module which is Cohen–Macaulay with
`Supp(M) = Spec(R)`, that is `depth_𝔪(M) = dim(R)` and `Supp(M) = Spec(R)`. Then every prime `𝔭`
of `R` satisfies `dim(R) = dim(R_𝔭) + dim(R/𝔭)`, the dimension of the localisation `R_𝔭` being
written as the height of `𝔭`. -/
@[stacks 0AAF "The source's `M` Cohen-Macaulay with `Spec(R) = Supp(M)` is the conjunction of
`Module.IsMaximalCohenMacaulay R M` (Definition 00NF, i.e. `depth_𝔪(M) = dim R`) and
`Module.support R M = Set.univ`, the two being equivalent to it as the source itself remarks;
`dim(R_𝔭)` is written `𝔭.height`.",
  ega "0 16.5.11",
  ega "0 16.5.10" "(ii), Supp M = Spec A", ega "IV 15.4.1" "special case"]
public theorem
    _root_.Module.IsMaximalCohenMacaulay.ringKrullDim_eq_height_add_ringKrullDim_quotient_of_support_eq_univ
      {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M] (hM : Module.IsMaximalCohenMacaulay R M)
    (hsupp : Module.support R M = Set.univ) (p : Ideal R) [p.IsPrime] :
    ringKrullDim R = p.height + ringKrullDim (R ⧸ p) := by
  have := wellFoundedLT_of_finiteDimensionalOrder (PrimeSpectrum R)
  have := wellFoundedGT_of_finiteDimensionalOrder (PrimeSpectrum R)
  set x : PrimeSpectrum R := ⟨p, ‹p.IsPrime›⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := p))
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (coheight_lt_top x).ne
  have hheight : height x = (m : ℕ∞) := by
    rw [← PrimeSpectrum.height_eq_orderHeight x, ← hm]
  obtain ⟨s, hmin, hmax, hlen⟩ :=
    exists_relSeries_covBy_and_isMin_head_and_isMax_last x hheight hn.symm
  have h := Module.IsMaximalCohenMacaulay.length_eq_ringKrullDim_of_support_eq_univ hM hsupp s
    hmin hmax
  rw [hlen] at h
  rw [← h, ← hm, ← coheight_eq_ringKrullDim_quotient x, ← hn]
  push_cast
  ring

end DCAG.CohenMacaulay.SupportDimFormula

namespace Module.IsMaximalCohenMacaulay

end Module.IsMaximalCohenMacaulay

@[expose] public section

namespace DCAG.CohenMacaulay.DimensionFormula

/-- **The dimension formula in a Cohen–Macaulay local ring.** If `R` is a Noetherian local
Cohen–Macaulay ring, that is `depth_𝔪(R) = dim R`, then every prime `𝔭` of `R` satisfies
`dim R = dim R_𝔭 + dim R/𝔭`, the dimension of the localisation `R_𝔭` being written as the
height of `𝔭`. -/
@[stacks 00NA "Cohen-Macaulayness of `R` is the hypothesis `Module.IsMaximalCohenMacaulay R R`,
i.e. `depth_𝔪(R) = dim R` (Definition 00N8); `dim(R_𝔭)` is written `𝔭.height`; the source's name
`d` for `dim R` is dropped.",
  ega "0 16.5.11" "case M = R",
  ega "0 16.5.10" "(ii) for M = A",
  ega "IV 15.4.1" "special case"]
public theorem _root_.Module.IsMaximalCohenMacaulay.ringKrullDim_eq_height_add_ringKrullDim_quotient
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hR : Module.IsMaximalCohenMacaulay R R) (p : Ideal R) [p.IsPrime] :
    ringKrullDim R = p.height + ringKrullDim (R ⧸ p) :=
  hR.ringKrullDim_eq_height_add_ringKrullDim_quotient_of_support_eq_univ
    (Module.support_self R) p

end DCAG.CohenMacaulay.DimensionFormula

end
