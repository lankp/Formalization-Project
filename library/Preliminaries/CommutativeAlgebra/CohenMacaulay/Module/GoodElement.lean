/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/Module/GoodElement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quotients of Cohen-Macaulay modules by good elements

We keep the notation of `Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DepthCoheight`, where
the
setup and the notion of a good element (Stacks 00N2) are defined.

## Main result

With the setup above, assume `d ≥ 1` and that `g` is good. Then `g` is a nonzerodivisor on `M`,
and `M / gM` is Cohen-Macaulay with the images of `f₁, …, f_{d-1}` forming a maximal
`(M / gM)`-regular sequence; concretely they form an `(M / gM)`-regular sequence and
`dim (Supp (M / gM)) = depth (M / gM) = d - 1`. This is Stacks Lemma 10.103.2, tag 00N4.

## Implementation notes

* The hypothesis `d ≥ 1` is essential: when `d = 0` the goodness condition is vacuous, so every
  `g` would be good, while the conclusion would falsely assert that an arbitrary `g ∈ m` is a
  nonzerodivisor on a nonzero dimension-zero Cohen-Macaulay module. It is therefore an explicit
  hypothesis.
* Part (b) bundles two claims: `M / gM` is Cohen-Macaulay, and `f₁, …, f_{d-1}` is a maximal
  `(M / gM)`-regular sequence. Since `M / gM` is Cohen-Macaulay, a regular sequence is maximal
  exactly when its length equals `depth (M / gM) = dim (Supp (M / gM))`, here `d - 1`; this is
  captured by additionally requiring `Module.supportDim R (M / gM) = d - 1` alongside
  Cohen-Macaulayness.
* Permutation invariance of regular sequences (Stacks 00LJ) is
  `IsLocalRing.isRegular_of_perm`.

## Also in this file

* `IsCohenMacaulay` and `IsMaximalRegularSequence` : the local-ring spelling of Stacks 00N3 used
  by Stacks 00N6, carrying `[Nontrivial M]` as an instance hypothesis, and maximal regular
  sequences in `m`.
* `depth_le_krullDim_zeroLocus_of_mem_associatedPrimes` : the depth-coheight bound Stacks 00LK,
  `depth M ≤ dim (R/p)` for every associated prime `p` of a finite nonzero module `M`.
-/

@[expose] public section

end

@[expose] public section

open IsLocalRing RingTheory.Sequence

/-- **Cohen-Macaulay module** (Stacks 00N3).
A finite, nonzero `R`-module `M` over a Noetherian local ring is *Cohen-Macaulay* if the
dimension of its support equals its depth (with respect to the maximal ideal):
`dim(Supp(M)) = depth(M)`. Here `Module.supportDim R M : WithBot ℕ∞` and
`Module.depthSup R (maximalIdeal R) M : ℕ∞` (coerced into `WithBot ℕ∞`).
We require `[Module.Finite R M]` and `[Nontrivial M]` (`M ≠ 0`), matching the prose
convention that Cohen-Macaulayness is defined for finite, nonzero modules. -/
@[ega "0 16.5.1" "nonzero-module clause", ega "IV 5.7.1" "F is Cohen–Macaulay at x", ega "IV 7.5.3"]
def IsCohenMacaulay (R : Type*) [CommRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] : Prop :=
  Module.supportDim R M = (Module.depthSup R (maximalIdeal R) M : WithBot ℕ∞)

/-! ### Supporting lemmas -/

/- **Depth–coheight bound — Stacks 00LK (the analytic heart of unmixedness 00N4).**
(The formal statement is
`depth_le_krullDim_zeroLocus_of_mem_associatedPrimes`, proved from the four lemmas
`nontrivial_of_mem_associatedPrimes`, `associatedPrime_lift_of_regular`,
`krullDim_zeroLocus_succ_le_of_lt`, and the engine `reg_seq_len_le_krullDim_zeroLocus`.)
For any finite, nonzero module `M` over a Noetherian local ring and any associated
prime `p ∈ Ass(M)`, the depth of `M` is bounded by the coheight of `p`, i.e. by the
Krull dimension `dim(R/p) = krullDim (V(p))` of the closed set cut out by `p`.

This is the general fact, about any finite module and with no Cohen–Macaulay hypothesis, on
which the unmixedness consequence rests.

The argument (Stacks 00LK). Let `d = depth M` and let `x₁,…,x_d ∈ m` be a maximal
`M`-regular sequence (the depth is the supremum of lengths of such sequences). Starting
from `p₀ = p ∈ Ass(M)`, iterate the **lifting step**:

* **(A) Lifting an associated prime along a regular element.** If `x ∈ m` is regular on a
  finite module `M'` and `p' ∈ Ass(M')`, then there is `p'' ∈ Ass(M'/xM')` with
  `p' ⊊ p''`. Proof: pick `m' ≠ 0` with `Ann(m') = p'`; since `x` is regular, `x ∉ p'`,
  and using **Krull's intersection theorem** (`⋂ₙ xⁿM' = 0` for finite `M'` over
  Noetherian local `R`, `x ∈ m`) one may assume the image `m̄` of `m'` is nonzero in
  `M'/xM'`; then `p' + (x) ⊆ Ann(m̄) ⊊ R`, and any associated prime `p''` of `R·m̄ ⊆ M'/xM'`
  contains `p' + (x) ⊋ p'`, so `p' ⊊ p''`.

Applying (A) to `M_{i} = M/(x₁,…,x_i)M` (with `x_{i+1}` regular on `M_i` since
`x₁,…,x_d` is `M`-regular) yields a strict chain `p = p₀ ⊊ p₁ ⊊ ⋯ ⊊ p_d` of primes all
containing `p`. This chain lives in `V(p) ≅ Spec(R/p)`, so `dim(R/p) = krullDim V(p) ≥ d
= depth M`.
-/
/-- A module possessing an associated prime is nonzero.
A `p ∈ Ass(M)` provides `x : M` with `p = (⊥ : Submodule R M).colon {x}` (radical); if `M`
were subsingleton then `x = 0`, `(⊥).colon {0} = ⊤`, and `p = ⊤.radical = ⊤`, contradicting
`p.IsPrime` (`p ≠ ⊤`). Formally: destruct `hp` to `⟨hpr, x, hx⟩`; by contradiction,
`Subsingleton` forces `x = 0`; compute `(⊥).colon {0} = ⊤` (`Submodule.mem_colon_singleton`)
and use `Ideal.radical_top`, contradicting `hpr.ne_top`. -/
theorem nontrivial_of_mem_associatedPrimes
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {p : Ideal R} (hp : p ∈ associatedPrimes R M) : Nontrivial M := by
  obtain ⟨hpr, x, hx⟩ := hp
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hx0 : x = 0 := Subsingleton.elim x 0
  subst hx0
  have htop : (⊥ : Submodule R M).colon {(0:M)} = ⊤ := by
    ext r
    simp [Submodule.mem_colon_singleton]
  rw [htop, Ideal.radical_top] at hx
  exact hpr.ne_top hx

/- **Lifting step (A) — Stacks 00LK core.** If `x ∈ m` is `M`-regular and `p ∈ Ass(M)`,
then there is `q ∈ Ass(M/xM)` with `p ⊊ q` (strict).
The argument: pick
`0 ≠ m'` with `Ann(m') = p`. Since `x` is `M`-regular, `x ∉ p`. Using **Krull's intersection
theorem** for finite modules (`⋂ₙ xⁿ·M = 0`, `Ideal.iInf_pow_smul_eq_bot_of_isLocalRing`)
one reduces to `m' ∉ xM`, so the image `m̄` of `m'` in `M/xM` is nonzero.
Then `p + (x) ⊆ Ann(m̄) ⊊ R`, and `R·m̄ ≅ R/Ann(m̄) ↪ M/xM` is nonzero, hence has an
associated prime `q` (`associatedPrimes.nonempty`); `q ⊇ Ann(m̄) ⊇ p + (x) ⊋ p`
(strict because `x ∈ q` but `x ∉ p`). Push `q ∈ Ass(R·m̄) ⊆ Ass(M/xM)` via
`associatedPrimes.subset_of_injective`. Here `QuotSMulTop x M = M ⧸ (x • ⊤)`. -/
open scoped Pointwise in
/-- If `x` is `M`-regular, then the annihilator (`⊥.colon`) of `x • w` equals that
of `w`. (`r • (x • w) = 0 ↔ x • (r • w) = 0 ↔ r • w = 0` using regularity of `x`.) -/
theorem ann_smul_regular {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {x : R} (hxreg : IsSMulRegular M x) (w : M) :
    (⊥ : Submodule R M).colon {x • w} = (⊥ : Submodule R M).colon {w} := by
  ext r
  rw [Submodule.mem_colon_singleton, Submodule.mem_colon_singleton]
  simp only [Submodule.mem_bot]
  constructor
  · intro h; apply hxreg; simp only [smul_zero]; rw [smul_comm]; exact h
  · intro h; rw [smul_comm, h, smul_zero]

open scoped Pointwise in
/-- `m ∈ (span {a})^k • ⊤ ↔ ∃ z, m = a^k • z`. -/
theorem mem_span_pow_smul {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (a : R) (m : M) (k : ℕ) :
    m ∈ ((Ideal.span {a})^k • (⊤ : Submodule R M)) ↔ ∃ z, m = a^k • z := by
  rw [Ideal.span_singleton_pow]
  rw [show (Ideal.span {a^k} • (⊤ : Submodule R M)) = a^k • ⊤ from
      (Submodule.ideal_span_singleton_smul (a^k) ⊤),
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩; exact ⟨z, trivial, rfl⟩

open scoped Pointwise in
/-- **Krull-intersection descent.** If `x ∈ m` is `M`-regular and `p = Ann(m')` with
`m' ≠ 0`, then there is `n` with `Ann(n) = p` and `n ∉ x • M` (its image in `M/xM` is
nonzero). The deepest external input here is the module form of **Krull's intersection
theorem** `Ideal.iInf_pow_smul_eq_bot_of_isLocalRing` (`⨅ i, (span x)^i • ⊤ = ⊥` for
finite `M` over a Noetherian local ring, applied to the proper ideal `(x)`). The descent
iterates `ann_smul_regular`: if every element with annihilator `p` lay in `x • M`, then
`m'` would lie in `(x)^k • M` for all `k`, hence in `⨅ = ⊥`, contradicting `m' ≠ 0`. -/
theorem descent_of_regular {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x)
    {p : Ideal R} (m' : M) (hm' : p = (⊥ : Submodule R M).colon {m'})
    (hm'ne : m' ≠ 0) :
    ∃ n : M, p = (⊥ : Submodule R M).colon {n} ∧ n ∉ x • (⊤ : Submodule R M) := by
  by_contra hcon
  push Not at hcon
  have hxtop : Ideal.span {x} ≠ (⊤ : Ideal R) := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    exact (maximalIdeal.isMaximal R).ne_top
      ((maximalIdeal R).eq_top_of_isUnit_mem hx h)
  have hkrull := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M) (Ideal.span {x}) hxtop
  have key : ∀ k : ℕ, ∃ z : M, m' = x^k • z ∧ p = (⊥ : Submodule R M).colon {z} := by
    intro k
    induction k with
    | zero => exact ⟨m', by simp, hm'⟩
    | succ k ih =>
      obtain ⟨z, hz, hpz⟩ := ih
      have hzin : z ∈ x • (⊤ : Submodule R M) := hcon z hpz
      rw [Submodule.mem_smul_pointwise_iff_exists] at hzin
      obtain ⟨w, _, hw⟩ := hzin
      refine ⟨w, ?_, ?_⟩
      · rw [hz, ← hw, pow_succ, mul_smul]
      · rw [hpz, ← hw, ann_smul_regular hxreg w]
  have hmem : m' ∈ ⨅ i : ℕ, (Ideal.span {x})^i • (⊤ : Submodule R M) := by
    rw [Submodule.mem_iInf]
    intro k
    rw [mem_span_pow_smul]
    obtain ⟨z, hz, _⟩ := key k
    exact ⟨z, hz⟩
  rw [hkrull, Submodule.mem_bot] at hmem
  exact hm'ne hmem

open scoped Pointwise in
/-- Lifting an associated prime along a regular element: if `x ∈ m` is regular on a finite
module `M` and `p ∈ Ass M`, then some `q ∈ Ass (M / xM)` strictly contains `p`. -/
theorem associatedPrime_lift_of_regular
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x)
    {p : Ideal R} (hp : p ∈ associatedPrimes R M) :
    ∃ q ∈ associatedPrimes R (QuotSMulTop x M), p < q := by
  -- `x ∉ p`, since `x` is `M`-regular and the union of associated primes is the
  -- complement of the regular elements.
  have hxnp : x ∉ p := by
    have hkey := biUnion_associatedPrimes_eq_compl_regular R M
    intro hxp
    have : x ∈ ⋃ q ∈ associatedPrimes R M, (q : Set R) := by
      rw [Set.mem_iUnion₂]; exact ⟨p, hp, hxp⟩
    rw [hkey] at this
    exact this hxreg
  -- Over a Noetherian ring, an associated prime is the *exact* annihilator of some `m'`.
  have hp' : IsAssociatedPrime p M := hp
  rw [isAssociatedPrime_iff] at hp'
  obtain ⟨_, m', hm'⟩ := hp'
  -- `m' ≠ 0` (else `p = ⊥.colon {0} = ⊤`, contradicting primality).
  have hm'ne : m' ≠ 0 := by
    intro h
    apply hp.isPrime.ne_top
    rw [hm', h]
    ext r
    simp [Submodule.mem_colon_singleton]
  -- Krull-intersection descent: find `n` with `Ann(n) = p` whose image in `M/xM` is nonzero.
  obtain ⟨n, hpn, hnx⟩ := descent_of_regular hx hxreg m' hm' hm'ne
  set N : Submodule R M := x • (⊤ : Submodule R M) with hN
  have hnbar : N.mkQ n ≠ 0 := by
    rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  -- Pick an associated prime `q` of `M/xM` lying above `Ann(n̄)` (Noetherian).
  obtain ⟨q, hqass, hqle⟩ :=
    exists_le_isAssociatedPrime_of_isNoetherianRing R (M := QuotSMulTop x M) (N.mkQ n) hnbar
  refine ⟨q, hqass, ?_⟩
  -- `p ≤ q`: every `r ∈ p = Ann(n)` kills `n̄`, hence lies in `Ann(n̄) ≤ q`.
  have hpq_le : p ≤ q := by
    intro r hr
    apply hqle
    rw [Submodule.mem_colon_singleton]
    simp only [Submodule.mem_bot]
    have hrn : r • n = 0 := by
      rwa [hpn, Submodule.mem_colon_singleton, Submodule.mem_bot] at hr
    change r • (N.mkQ n) = 0
    rw [← LinearMap.map_smul, hrn, map_zero]
  -- `x ∈ q`: `x` kills `n̄` (as `x • n ∈ x • ⊤`), so `x ∈ Ann(n̄) ≤ q`.
  have hxq : x ∈ q := by
    apply hqle
    rw [Submodule.mem_colon_singleton]
    simp only [Submodule.mem_bot]
    change x • (N.mkQ n) = 0
    rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hN,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨n, trivial, rfl⟩
  -- `p ≤ q` and `x ∈ q \ p` give the strict containment `p < q`.
  exact lt_of_le_of_ne hpq_le (fun heq => hxnp (heq ▸ hxq))

/-- **Chain-to-krullDim step.** A strict containment `p ⊊ q` of primes bumps the Krull dimension of
the zero locus by at least one: `krullDim V(q) + 1 ≤ krullDim V(p)`. Informally,
`V(q) = zeroLocus q ⊆ zeroLocus p = V(p)` (since `p ≤ q`); prepending the point `⟨p, _⟩` (which
lies in `V(p)` and is strictly below every point of `V(q) ⊆ V(p)`, as `p < q ≤ r` for `r ∈ V(q)`)
to any `LTSeries` in `V(q)` lengthens it by one inside `V(p)`. The inclusion `V(q) ⊆ V(p)` is
`PrimeSpectrum.zeroLocus_anti_mono` of `p ≤ q` (i.e. `hpq.le`). The `+1` comes from `p` being a
strict lower bound for all of `V(q)`. -/
theorem krullDim_zeroLocus_succ_le_of_lt
    {R : Type*} [CommRing R]
    {p q : Ideal R} (hp : p.IsPrime) (hq : q.IsPrime) (hpq : p < q) :
    Order.krullDim (PrimeSpectrum.zeroLocus (q : Set R)) + 1 ≤
      Order.krullDim (PrimeSpectrum.zeroLocus (p : Set R)) := by
  have hsub : PrimeSpectrum.zeroLocus (q : Set R) ⊆ PrimeSpectrum.zeroLocus (p : Set R) :=
    PrimeSpectrum.zeroLocus_anti_mono hpq.le
  have hincl : StrictMono (Set.inclusion hsub) := Subtype.strictMono_coe _
  have hppt : (⟨p, hp⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.zeroLocus (p : Set R) := by
    rw [PrimeSpectrum.mem_zeroLocus]
  -- nonemptiness of V(q)
  have hne : Nonempty ↥(PrimeSpectrum.zeroLocus (q : Set R)) := by
    refine ⟨⟨⟨q, hq⟩, ?_⟩⟩
    rw [PrimeSpectrum.mem_zeroLocus]
  -- key: each chain in V(q) gives a chain of length +1 in V(p)
  have key : ∀ l : LTSeries ↥(PrimeSpectrum.zeroLocus (q : Set R)),
      ((l.length : WithBot ℕ∞) + 1) ≤ Order.krullDim ↥(PrimeSpectrum.zeroLocus (p : Set R)) := by
    intro l
    let l' : LTSeries ↥(PrimeSpectrum.zeroLocus (p : Set R)) := l.map (Set.inclusion hsub) hincl
    let b : ↥(PrimeSpectrum.zeroLocus (p : Set R)) := ⟨⟨p, hp⟩, hppt⟩
    have hbhead : (b, l'.head) ∈
      {x : ↥(PrimeSpectrum.zeroLocus (p : Set R)) × _ | x.fst < x.snd} := by
      change b < l'.head
      have hh : (l.head : PrimeSpectrum R) ∈ PrimeSpectrum.zeroLocus (q : Set R) := l.head.property
      simp only [PrimeSpectrum.mem_zeroLocus] at hh
      change (⟨⟨p, hp⟩, hppt⟩ : ↥(PrimeSpectrum.zeroLocus (p : Set R))) < l'.head
      rw [Subtype.mk_lt_mk]
      change (⟨p, hp⟩ : PrimeSpectrum R) < (l.head : PrimeSpectrum R)
      rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
      calc p < q := hpq
        _ ≤ (l.head : PrimeSpectrum R).asIdeal := hh
    let l'' : LTSeries ↥(PrimeSpectrum.zeroLocus (p : Set R)) := l'.cons b hbhead
    have hlen : l''.length = l.length + 1 := by
      rw [RelSeries.cons_length]; rfl
    have hkd := Order.LTSeries.length_le_krullDim l''
    rw [hlen] at hkd
    push_cast at hkd
    exact hkd
  -- assemble: krullDim V(q) + 1 ≤ krullDim V(p)
  rw [Order.krullDim_eq_iSup_length (α := ↥(PrimeSpectrum.zeroLocus (q : Set R)))]
  rw [← WithBot.coe_one, ← WithBot.coe_add, ENat.iSup_add, WithBot.coe_iSup (OrderTop.bddAbove _)]
  refine iSup_le fun l => ?_
  have hkl := key l
  push_cast at hkl ⊢
  exact hkl

/-- **Engine for Stacks 00LK.** For `p ∈ Ass(M)` and any `M`-regular sequence `rs` in `m`,
the length of `rs` is at most `krullDim V(p)`. Proven by induction on `rs`: the empty
sequence gives `0 ≤ krullDim V(p)` (nonneg, as `p ∈ V(p)` makes it nonempty); the cons step
`x :: rs` uses `isRegular_cons_iff` (`x` is `M`-regular and `rs` is `QuotSMulTop x M`-regular),
lifts `p` to `q ∈ Ass(QuotSMulTop x M)` with `p < q` via `associatedPrime_lift_of_regular`,
applies the IH to `(QuotSMulTop x M, q, rs)`, and combines with
`krullDim_zeroLocus_succ_le_of_lt`. (No `[Nontrivial M]` needed: `hp` already witnesses it.) -/
theorem reg_seq_len_le_krullDim_zeroLocus
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (p : Ideal R) (hp : p ∈ associatedPrimes R M)
    (rs : List R) (hmem : ∀ r ∈ rs, r ∈ maximalIdeal R) (hreg : IsRegular M rs) :
    (rs.length : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum.zeroLocus (p : Set R)) := by
  induction rs generalizing M p with
  | nil =>
      simp only [List.length_nil, Nat.cast_zero]
      have hpprime : p.IsPrime := hp.isPrime
      have : Nonempty (PrimeSpectrum.zeroLocus (p : Set R)) :=
        ⟨⟨⟨p, hpprime⟩, by rw [PrimeSpectrum.mem_zeroLocus]⟩⟩
      exact Order.krullDim_nonneg_iff.mpr inferInstance
  | cons x rs ih =>
      rw [isRegular_cons_iff] at hreg
      obtain ⟨hxreg, hrsreg⟩ := hreg
      have hxmem : x ∈ maximalIdeal R := hmem x (by simp)
      have hmem' : ∀ r ∈ rs, r ∈ maximalIdeal R := fun r hr => hmem r (List.mem_cons_of_mem x hr)
      obtain ⟨q, hq, hpq⟩ := associatedPrime_lift_of_regular hxmem hxreg hp
      have : Nontrivial (QuotSMulTop x M) := nontrivial_of_mem_associatedPrimes hq
      have hih := ih (M := QuotSMulTop x M) q hq hmem' hrsreg
      calc ((x :: rs).length : WithBot ℕ∞)
          = (rs.length : WithBot ℕ∞) + 1 := by push_cast [List.length_cons]; ring
        _ ≤ Order.krullDim (PrimeSpectrum.zeroLocus (q : Set R)) + 1 := by gcongr
        _ ≤ Order.krullDim (PrimeSpectrum.zeroLocus (p : Set R)) :=
          krullDim_zeroLocus_succ_le_of_lt hp.isPrime hq.isPrime hpq

/-- The depth-coheight bound (Stacks 00LK): for an associated prime `p` of a finite nonzero
module `M`, `depth M ≤ krullDim (V p) = dim (R / p)`. -/
@[ega "0 16.4.6" "(iii)", ega "IV 21.1.10" "partial"]
theorem depth_le_krullDim_zeroLocus_of_mem_associatedPrimes
    {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (p : Ideal R) (hp : p ∈ associatedPrimes R M) :
    (Module.depthSup R (maximalIdeal R) M : WithBot ℕ∞) ≤
      Order.krullDim (PrimeSpectrum.zeroLocus (p : Set R)) := by
  -- Reduce `depth = sSup {regular-seq lengths}` to the per-sequence bound
  -- `reg_seq_len_le_krullDim_zeroLocus`, pushing the `ℕ∞ → WithBot ℕ∞` coercion through `sSup`.
  have hpprime : p.IsPrime := hp.isPrime
  have hne : Order.krullDim (PrimeSpectrum.zeroLocus (p : Set R)) ≠ ⊥ := by
    rw [Order.krullDim_ne_bot_iff]
    exact ⟨⟨⟨p, hpprime⟩, by rw [PrimeSpectrum.mem_zeroLocus]⟩⟩
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hne
  rw [← hk]
  rw [show Module.depthSup R (maximalIdeal R) M
      = sSup {n : ℕ∞ | ∃ rs : List R, (rs.length : ℕ∞) = n ∧ (∀ r ∈ rs, r ∈ maximalIdeal R)
          ∧ RingTheory.Sequence.IsRegular M rs} from rfl]
  rw [WithBot.coe_le_coe]
  apply sSup_le
  rintro n ⟨rs, rfl, hmem, hreg⟩
  have h := reg_seq_len_le_krullDim_zeroLocus p hp rs hmem hreg
  rw [← hk] at h
  exact_mod_cast h

end
