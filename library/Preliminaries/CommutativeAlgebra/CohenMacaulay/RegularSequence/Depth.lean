/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/RegularSequence/Depth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.ENatToNat
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama

/-!
# Depth of a Noetherian local ring

## Main results

* `depth_le_supportDim_self_quot`: the depth of `R ⧸ rR` is at most the dimension of its support.
* `exists_isRegular_length_eq_depth_of_cohenMacaulay`: a Cohen–Macaulay local ring has a regular
  sequence whose length is the depth.
* `exists_isRegular_length_eq_depth_of_depth_ne_top`: a finite module of finite depth has a regular
  sequence whose length is the depth.
-/

@[expose] public section

/-! ### Cohen-Macaulayness descends to a quotient by a regular element

The statement `cohenMacaulay_quotient_span_singleton_of_isSMulRegular` is assembled by
antisymmetry from three pieces: `depth_le_supportDim_self_quot`,
`supportDim_le_depth_quotSMulTop_of_cohenMacaulay`, and the characterization
`cohenMacaulay_quot_iff_depth_eq_supportDim`.
-/

/-- A module of support dimension `e` has depth at most `e`. -/
private theorem depthSup_le_of_supportDim_eq {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] (e : ℕ∞)
    (he : Module.supportDim R M = e) : Module.depthSup R (IsLocalRing.maximalIdeal R) M ≤ e := by
  rw [Module.depthSup]
  refine sSup_le ?_
  rintro n ⟨rs, rfl, -, hreg⟩
  have heq := Module.supportDim_add_length_eq_supportDim_of_isRegular rs hreg
  rw [he] at heq
  induction hb : Module.supportDim R (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M)) using
    WithBot.recBotCoe with
  | bot => simp [hb] at heq
  | coe v =>
    rw [hb] at heq
    norm_cast at heq
    exact heq ▸ le_add_self

/-- A module of finite support dimension has finite depth. -/
private theorem depthSup_ne_top_of_supportDim_eq {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] (e : ℕ)
    (he : Module.supportDim R M = e) : Module.depthSup R (IsLocalRing.maximalIdeal R) M ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top e) (depthSup_le_of_supportDim_eq e (by rw [he]; rfl))

/-- The Krull dimension of a Noetherian local ring is a natural number. -/
private theorem exists_natCast_eq_ringKrullDim (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) := by
  have hne_top : ringKrullDim R ≠ ⊤ := ringKrullDim_ne_top
  have hnonneg : 0 ≤ ringKrullDim R := ringKrullDim_nonneg_of_nontrivial
  obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot WithBot.zero_ne_bot hnonneg)
  lift y to ℕ using fun h => hne_top (by rw [← hy, h]; rfl) with n
  exact ⟨n, hy.symm⟩

/-- **Depth ≤ supportDim for `QuotSMulTop r R`** (general inequality, Stacks 00LK).
For a Noetherian local ring `R` and the finite module `N = QuotSMulTop r R`, the
depth of `N` along `m_R` is at most its support dimension.

*Proof.*  No Rees theorem is needed.  For any
`N`-regular sequence `xs ⊆ m_R` of length `k`, the dimension-drop lemma
`Module.supportDim_add_length_eq_supportDim_of_isRegular xs` gives
`supportDim R (N ⧸ ofList xs • ⊤) + k = supportDim R N`; since supportDim of a
(possibly zero) module is `≥ ⊥` and is `≥ 0` when nonzero, `k ≤ supportDim R N`.
As `Module.depthSup R m_R N = sSup {k | ∃ such xs}`, taking the sSup gives
`depth ≤ supportDim`.  Cite: `Module.supportDim_add_length_eq_supportDim_of_isRegular`,
`Module.depthSup` (its `sSup` definition), `sSup_le`. -/
theorem depth_le_supportDim_self_quot {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {r : R} (hrm : r ∈ IsLocalRing.maximalIdeal R) :
    (↑(Module.depthSup R (IsLocalRing.maximalIdeal R) (QuotSMulTop r R)) : WithBot ℕ∞) ≤
      Module.supportDim R (QuotSMulTop r R) := by
  -- `r ∈ m_R` rules out the edge case `N = 0`, where `depth = 0 > ⊥ = supportDim`.
  -- Bound each regular-sequence length by supportDim via
  -- `Module.supportDim_add_length_eq_supportDim_of_isRegular`, then take the sSup.
  set N := QuotSMulTop r R with hN
  have : Nontrivial N := nontrivial_quotSMulTop_of_mem_maximalIdeal R hrm
  -- `supportDim R N ≠ ⊥` because `N` is nonzero.
  have hbot : Module.supportDim R N ≠ ⊥ := by
    change Order.krullDim ↑(Module.support R N) ≠ ⊥
    rw [Ne, Order.krullDim_eq_bot_iff, not_isEmpty_iff]
    have hne : Module.support R N ≠ ∅ := by
      rw [Ne, Module.support_eq_empty_iff]
      exact not_subsingleton N
    rw [← Set.nonempty_iff_ne_empty] at hne
    exact hne.to_subtype
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp hbot
  -- `he : ↑e = supportDim R N`.  Reduce the goal to `depth ≤ e` in `ℕ∞`.
  rw [← he, WithBot.coe_le_coe]
  exact depthSup_le_of_supportDim_eq e he.symm

/- **supportDim ≤ depth for `QuotSMulTop r R` from Cohen–Macaulayness** (Stacks 00LF).
For a Noetherian Cohen–Macaulay local ring `R` and a regular element `r ∈ m_R`,
there is a regular sequence on `N = QuotSMulTop r R` lying in `m_R` whose length
is at least `supportDim R N`
(`exists_isRegular_quotSMulTop_length_ge_supportDim_of_cohenMacaulay`), whence
`supportDim R N ≤ depth R m_R N` (`supportDim_le_depth_quotSMulTop_of_cohenMacaulay`).

INFORMAL PROOF (Stacks 00LK / 00N6).  Because `R` is CM of dimension
`d = ringKrullDim R = supportDim R R = depth R m_R R`, the depth `sSup` is attained
by a *maximal* `R`-regular sequence in `m_R` of length exactly `d`
(the depth-index set `{k | ∃ regular seq in m_R of length k}` is a nonempty —
`0` via `IsRegular.nil` — subset of the finite chain `{0,…,d}` bounded above by
`d` via `Module.supportDim_add_length_eq_supportDim_of_isRegular`, so its `sSup`
is its maximum and lies in the set).  Every regular element `r ∈ m_R` extends to
such a maximal regular sequence with `r` as its head (Stacks 00LK: regular
sequences in `m_R` extend to maximal ones, all of common length `depth`; the
head-placement uses prime avoidance over `associatedPrimes`).  Dropping `r` via
`RingTheory.Sequence.isRegular_cons_iff` leaves an `N`-regular sequence `rs` in
`m_R` of length `d - 1`; by `Module.supportDim_quotSMulTop_succ_eq_supportDim`,
`supportDim R N + 1 = supportDim R R = d`, so `supportDim R N = d - 1 = ↑rs.length`.

The argument goes through depth: positive support dimension alone does not give a regular
element of `m_R` on a module (for `R = PowerSeries ℚ` and `M = (R⧸m) × R`, the embedded
associated prime `m_R` coexists with support of dimension one). -/

/-- Depth attainment: a finite depth is the length of a regular sequence in `m_R`. -/
private theorem exists_isRegular_length_eq_depth_aux {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Nontrivial M]
    (hfin : Module.depthSup R (IsLocalRing.maximalIdeal R) M ≠ ⊤) :
    ∃ ms : List R,
      (∀ x ∈ ms, x ∈ IsLocalRing.maximalIdeal R) ∧
        RingTheory.Sequence.IsRegular M ms ∧
        ((ms.length : ℕ∞) = Module.depthSup R (IsLocalRing.maximalIdeal R) M) := by
  classical
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin
  set m := IsLocalRing.maximalIdeal R with hm
  set S :=
    {n : ℕ∞ |
      ∃ rs : List R, ↑rs.length = n ∧ (∀ r ∈ rs, r ∈ m) ∧ RingTheory.Sequence.IsRegular M rs} with
    hS
  have hdepthS : Module.depthSup R m M = sSup S := by rw [Module.depthSup]
  have h0S : (0 : ℕ∞) ∈ S := by
    refine ⟨[], by simp, by simp, RingTheory.Sequence.IsRegular.nil R M⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  -- bound: every x ∈ S ≤ ↑d, since x ≤ sSup S = depth = ↑d
  have hbound : ∀ x ∈ S, x ≤ (d : ℕ∞) := by
    intro x hx
    have hxle : x ≤ sSup S := le_sSup hx
    rw [← hdepthS, ← hd] at hxle
    exact hxle
  -- attainment: sSup S ∈ S
  have hattain : sSup S ∈ S := by
    set T : Set ℕ := {k : ℕ | (k : ℕ∞) ∈ S} with hT
    have hTne : T.Nonempty :=
      ⟨0, by
        rw [hT, Set.mem_ofPred_eq, Nat.cast_zero]; exact h0S⟩
    have hTbdd : BddAbove T :=
      ⟨d, fun k hk => by
        have : (k : ℕ∞) ≤ (d : ℕ∞) := hbound _ hk
        exact_mod_cast this⟩
    have hmem := Nat.sSup_mem hTne hTbdd
    have hkey : sSup S = ((sSup T : ℕ) : ℕ∞) := by
      apply le_antisymm
      · apply sSup_le
        intro x hx
        have hxd : x ≤ (d : ℕ∞) := hbound x hx
        have hxne : x ≠ ⊤ := by
          rintro rfl; simp only [top_le_iff] at hxd; exact absurd hxd (by simp)
        lift x to ℕ using hxne with k
        have hkT : k ∈ T := hx
        have : k ≤ sSup T := le_csSup hTbdd hkT
        exact_mod_cast this
      · exact le_sSup hmem
    rw [hkey]; exact hmem
  obtain ⟨ms, hlen, hmem, hreg⟩ := hattain
  refine ⟨ms, hmem, hreg, ?_⟩
  rw [hlen, ← hdepthS]

/-- **Depth attainment.**  In a Noetherian Cohen–Macaulay local ring `R`,
the depth `sSup` is attained: there is an `R`-regular sequence in `m_R` of length
exactly `ringKrullDim R`.

INFORMAL PROOF.  Let `d = ringKrullDim R`
and `S = {n : ℕ∞ | ∃ rs, ↑rs.length = n ∧ (∀ x ∈ rs, x ∈ m_R) ∧ IsRegular R rs}`
be the depth index set, so `Module.depthSup R m_R R = sSup S`.
* `0 ∈ S` via `RingTheory.Sequence.IsRegular.nil` (`R` nontrivial, local).
* `S` is bounded above by `d`: for `rs ∈ S`,
  `Module.supportDim_add_length_eq_supportDim_of_isRegular` +
  `Module.supportDim_self_eq_ringKrullDim` give `↑rs.length ≤ d`.
* CM unfolds to `depth R m_R R = supportDim R R = d`, so `sSup S = d`.
A nonempty subset of `ℕ∞` bounded above by the finite `d` attains its `sSup`
(`Nat.sSup_mem` through the order-iso on the finite part of `ℕ∞`), so `d ∈ S`:
there is an honest regular sequence of length `d`.  CM enters only to evaluate
`depth = d`. -/
@[ega "0 16.5.9" "special case"]
theorem exists_isRegular_length_eq_depth_of_cohenMacaulay {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (hCM : IsCohenMacaulayLocalRing R) :
    ∃ ss : List R,
      (∀ x ∈ ss, x ∈ IsLocalRing.maximalIdeal R) ∧
        RingTheory.Sequence.IsRegular R ss ∧
        ((ss.length : ℕ∞) = Module.depthSup R (IsLocalRing.maximalIdeal R) R) := by
  classical
  have hCM' := hCM
  unfold IsCohenMacaulayLocalRing IsCohenMacaulayModule at hCM'
  have hsd : Module.supportDim R R = ringKrullDim R := Module.supportDim_self_eq_ringKrullDim R
  rw [Module.supportDim] at hsd
  rw [hsd] at hCM'
  refine exists_isRegular_length_eq_depth_aux fun htop => ringKrullDim_ne_top (R := R) ?_
  rw [htop] at hCM'
  rw [← hCM']; rfl

/-- **Depth attainment for a finite module with finite depth** (general; no CM).
If `Module.depthSup R m_R M ≠ ⊤`, the depth `sSup` over the regular-sequence index set
is attained: there is an `M`-regular sequence in `m_R` of length exactly
`Module.depthSup R m_R M`.

INFORMAL PROOF.  `Module.depthSup R m_R M = sSup S` where `S = {n : ℕ∞ | ∃ rs,
↑rs.length = n ∧ entries ∈ m_R ∧ IsRegular M rs}`.  `0 ∈ S` via `IsRegular.nil`
(needs `[Nontrivial M]`).  Since `sSup S = depth ≠ ⊤`, every element of `S` is `≤
sSup S < ⊤`, so `S` transports to a nonempty subset `T ⊆ ℕ` bounded above by the
finite value of `sSup S`; `Nat.sSup_mem` gives `sSup T ∈ T`, and `sSup S = ↑(sSup T)`
by antisymmetry, so `sSup S ∈ S`.  This is the attainment argument of
`exists_isRegular_length_eq_depth_of_cohenMacaulay`, with the finiteness coming from the
hypothesis `hfin` instead of CM. -/
@[ega "0 16.5.9" "special case"]
theorem exists_isRegular_length_eq_depth_of_depth_ne_top {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M]
    (hfin : Module.depthSup R (IsLocalRing.maximalIdeal R) M ≠ ⊤) :
    ∃ ms : List R,
      (∀ x ∈ ms, x ∈ IsLocalRing.maximalIdeal R) ∧
        RingTheory.Sequence.IsRegular M ms ∧
        ((ms.length : ℕ∞) = Module.depthSup R (IsLocalRing.maximalIdeal R) M) := by
  exact exists_isRegular_length_eq_depth_aux hfin

-- needed: `depth_quotSMulTop_succ_le_depth`'s `decide` on `¬0 ≤ none` in `ℕ∞` only reduces
-- its `Decidable` instance at `default` transparency
set_option backward.isDefEq.respectTransparency false in
/-- **Depth drops by at least one modulo a regular element.**  For an `R`-regular element
`r ∈ m_R`, the depth of `N = QuotSMulTop r R` drops by at least one:
`depth R m_R N + 1 ≤ depth R m_R R`.

INFORMAL PROOF.  Let `SN`, `SR`
be the depth index sets for `N` and `R`.  For any `N`-regular `us` in `m_R` of
length `k`, `RingTheory.Sequence.isRegular_cons_iff` with `⟨hr, hus⟩` makes `r :: us`
an `R`-regular sequence in `m_R` of length `k + 1`; hence `k + 1 ∈ SR` whenever
`k ∈ SN` (transported to ℕ∞).  Since `depth N` is finite and attained
(`exists_isRegular_length_eq_depth_of_depth_ne_top`), this gives `sSup SN + 1 ≤ sSup SR`,
i.e. `depth N + 1 ≤ depth R`. -/
@[ega "0 16.4.6" "(ii)", sga "2 III 2.5" "partial", sga "2 XII 3.4" "partial"]
theorem depth_quotSMulTop_succ_le_depth {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {r : R} (hr : IsSMulRegular R r) (hrm : r ∈ IsLocalRing.maximalIdeal R) :
    Module.depthSup R (IsLocalRing.maximalIdeal R) (QuotSMulTop r R) + 1 ≤
      Module.depthSup R (IsLocalRing.maximalIdeal R) R := by
  classical
  set m := IsLocalRing.maximalIdeal R with hm
  set N := QuotSMulTop r R with hN
  -- `N` is nontrivial (`r ∈ m_R` is a non-unit, so `r • ⊤ ≠ ⊤`).
  have hNnt : Nontrivial N := nontrivial_quotSMulTop_of_mem_maximalIdeal R hrm
  -- `depth N ≠ ⊤`: regular-seq lengths on `N` are bounded by `supportDim N`, which is
  -- finite since `supportDim N + 1 = supportDim R = ringKrullDim R < ⊤`.
  have hNfin : Module.depthSup R m N ≠ ⊤ := by
    -- ringKrullDim R = ↑d (finite).
    obtain ⟨d, hd⟩ := exists_natCast_eq_ringKrullDim R
    -- supportDim N + 1 = supportDim R = ringKrullDim R = ↑d.
    have hsuppN : Module.supportDim R N + 1 = Module.supportDim R R := by
      have := Module.supportDim_quotSMulTop_succ_eq_supportDim (R := R) (M := R) hr hrm
      simpa [hN] using this
    have hself : Module.supportDim R R = ringKrullDim R := Module.supportDim_self_eq_ringKrullDim R
    -- supportDim N = ↑e for some e : ℕ (e = d - 1).  Bound regular-seq lengths by e.
    obtain ⟨e, he⟩ : ∃ e : ℕ, Module.supportDim R N = (e : WithBot ℕ∞) := by
      have hsumeq : Module.supportDim R N + 1 = (d : WithBot ℕ∞) := by rw [hsuppN, hself, hd]
      have hne_bot : Module.supportDim R N ≠ ⊥ := by
        intro hxb
        rw [hxb, WithBot.bot_add] at hsumeq
        exact absurd hsumeq (by simp)
      have hne_top : Module.supportDim R N ≠ (⊤ : WithBot ℕ∞) := by
        intro hxt
        rw [hxt, show (⊤ : WithBot ℕ∞) + 1 = ⊤ from rfl] at hsumeq
        have : ((d : ℕ∞) : WithBot ℕ∞) ≠ ⊤ := by exact_mod_cast (ENat.natCast_ne_top d)
        exact this hsumeq.symm
      obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.mp hne_bot
      have hyt : y ≠ ⊤ := by
        rintro rfl; rw [← hy] at hne_top; simp at hne_top
      lift y to ℕ using hyt with e
      exact ⟨e, hy.symm⟩
    exact depthSup_ne_top_of_supportDim_eq e he
  -- Depth attainment for `N`: an `N`-regular `us` in `m` of length `depth N`.
  obtain ⟨us, husmem, husreg, huslen⟩ :=
    exists_isRegular_length_eq_depth_of_depth_ne_top (M := N) hNfin
  -- `r :: us` is `R`-regular in `m` of length `depth N + 1`, so it sits in `S_R`.
  set SR :=
    {n : ℕ∞ |
      ∃ rs : List R, ↑rs.length = n ∧ (∀ r ∈ rs, r ∈ m) ∧ RingTheory.Sequence.IsRegular R rs} with
    hSR
  have hmemSR : (Module.depthSup R m N + 1) ∈ SR := by
    refine ⟨r :: us, ?_, ?_, ?_⟩
    · rw [List.length_cons, Nat.cast_add, Nat.cast_one, huslen]
    · intro x hx
      rcases List.mem_cons.mp hx with h | h
      · rw [h]; exact hrm
      · exact husmem x h
    · rw [RingTheory.Sequence.isRegular_cons_iff]
      exact ⟨hr, husreg⟩
  have hdepthSR : Module.depthSup R m R = sSup SR := by rw [Module.depthSup]
  rw [hdepthSR]
  exact le_sSup hmemSR

-- needed: `depth_self_ne_top`'s `decide` on `¬0 ≤ none` in `ℕ∞` only reduces its
-- `Decidable` instance at `default` transparency
set_option backward.isDefEq.respectTransparency false in
/-- **`depth R m_R R` is finite** for a Noetherian local ring `R`.
Regular-sequence lengths in `m_R` are bounded by `supportDim R R = ringKrullDim R`,
which is finite (`ringKrullDim_ne_top`), so the depth `sSup` is `≠ ⊤`.  No
Cohen–Macaulay hypothesis is needed. -/
@[ega "0 16.4.5" "prof(A) < +∞ for M = A", sga "2 III 2.7" "special case"]
theorem depth_self_ne_top {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    Module.depthSup R (IsLocalRing.maximalIdeal R) R ≠ ⊤ := by
  classical
  obtain ⟨d, hd⟩ := exists_natCast_eq_ringKrullDim R
  exact depthSup_ne_top_of_supportDim_eq d (by rw [Module.supportDim_self_eq_ringKrullDim, hd])

end
