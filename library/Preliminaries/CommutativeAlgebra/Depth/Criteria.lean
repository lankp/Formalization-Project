/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Depth/Criteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.KrullDimension.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.Flat
import Mathlib.Tactic.Monotonicity.Lemmas
import Preliminaries.CommutativeAlgebra.Depth.Dimension
import Preliminaries.CommutativeAlgebra.Depth.ShortExact
import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.MinimalPrimes
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.MoreOnAlgebra.Equidimensional.FlatLocal
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama

/-!
# Depth and regular sequences

Let `R` be a commutative ring, `I ⊆ R` an ideal and `M` a finite `R`-module.

## Main results

* `Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append`: over a Noetherian ring,
  `depth_I(M ⧸ xM) + 1 = depth_I(M)` for a nonzerodivisor `x ∈ I` on `M`, and every `M`-regular
  sequence in `I` extends to one of length `depth_I(M)` if `IM ≠ M`.
* `Module.depth_eq_iSup_isWeaklyRegular_length`: the `I`-depth of `M` is the supremum of the lengths
  of the weakly `M`-regular sequences in `I`.
* `Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes`: `depth(M) ≤ dim(R ⧸ 𝔭)` for
  `𝔭 ∈ Ass(M)`, over a Noetherian local ring.

## References

* [Stacks Project, Tag 090R](https://stacks.math.columbia.edu/tag/090R)
* [Stacks Project, Tag 0AUI](https://stacks.math.columbia.edu/tag/0AUI)
* [Stacks Project, Tag 0BK4](https://stacks.math.columbia.edu/tag/0BK4)
-/

@[expose] public section

universe u v

@[expose] public section

namespace DCAG.Depth.WeaklyRegularLength

open Pointwise RingTheory.Sequence

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- If `I • M ≠ M`, then a weakly `M`-regular sequence with all terms in `I` is `M`-regular:
the sequence generates an ideal contained in `I`, so `M/(f₁, …, f_r)M ≠ 0` comes for free. -/
private theorem isRegular_iff_isWeaklyRegular_of_smul_top_ne_top {I : Ideal R}
    (hI : I • (⊤ : Submodule R M) ≠ ⊤) {rs : List R} (hmem : ∀ r ∈ rs, r ∈ I) :
    IsRegular M rs ↔ IsWeaklyRegular M rs := by
  rw [isRegular_iff]
  refine and_iff_left fun hc => hI (le_antisymm le_top ?_)
  calc (⊤ : Submodule R M) = Ideal.ofList rs • ⊤ := hc
    _ ≤ I • ⊤ := Submodule.smul_mono_left (Ideal.span_le.mpr hmem)

/-- Every sequence is weakly regular on the zero module: each of the quotients
`M/(f₁, …, f_{i-1})M` is zero, and every element is a nonzerodivisor on the zero module. -/
private theorem isWeaklyRegular_of_subsingleton [Subsingleton M] (rs : List R) :
    IsWeaklyRegular M rs :=
  (isWeaklyRegular_iff_Fin M rs).mpr fun _ _ _ _ => Subsingleton.elim _ _

/-- An element `a` acting on `M` as the identity may be prefixed to an arbitrary sequence to
give a weakly `M`-regular one: `a` is a nonzerodivisor on `M`, and `M/aM = 0` so the rest of
the sequence is unconstrained. -/
private theorem isWeaklyRegular_cons_of_smul_eq_self {a : R} (ha : ∀ m : M, a • m = m)
    (rs : List R) : IsWeaklyRegular M (a :: rs) := by
  have hreg : IsSMulRegular M a := fun x y hxy => by simpa only [ha] using hxy
  have : Subsingleton (QuotSMulTop a M) :=
    Submodule.Quotient.subsingleton_iff.mpr <| le_antisymm le_top fun x _ =>
      ha x ▸ Submodule.smul_mem_pointwise_smul x a ⊤ Submodule.mem_top
  exact .cons hreg (isWeaklyRegular_of_subsingleton _)

/-- Nakayama's lemma in the form used here: if `N` is a finitely generated submodule with
`N ≤ I • N`, then some element of `I` acts on `N` as the identity. -/
private theorem exists_mem_and_smul_eq_self_of_fg_of_le_smul (I : Ideal R) (N : Submodule R M)
    (hn : N.FG) (hin : N ≤ I • N) : ∃ a ∈ I, ∀ n ∈ N, a • n = n := by
  obtain ⟨r, hr, hrN⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I N hn hin
  refine ⟨1 - r, by simpa only [neg_sub] using (Ideal.neg_mem_iff I).mpr hr, fun n hn => ?_⟩
  rw [sub_smul, one_smul, hrN n hn, sub_zero]

/-- If `I • M = M` for a finite `R`-module `M`, then `I` contains weakly `M`-regular sequences
of every length, so the supremum of their lengths is `⊤`. -/
private theorem iSup_isWeaklyRegular_length_eq_top_of_smul_top_eq_top [Module.Finite R M]
    (I : Ideal R) (h : I • (⊤ : Submodule R M) = ⊤) :
    ⨆ rs ∈ {rs : List R | (∀ r ∈ rs, r ∈ I) ∧ IsWeaklyRegular M rs}, (rs.length : ℕ∞) = ⊤ := by
  obtain ⟨a, haI, ha⟩ :=
    exists_mem_and_smul_eq_self_of_fg_of_le_smul I ⊤ Module.Finite.fg_top h.ge
  refine ENat.eq_top_iff_forall_ge.mpr fun n => ?_
  have hmem : List.replicate (n + 1) a ∈
      {rs : List R | (∀ r ∈ rs, r ∈ I) ∧ IsWeaklyRegular M rs} := by
    refine ⟨fun x hx => List.eq_of_mem_replicate hx ▸ haI, ?_⟩
    rw [List.replicate_succ]
    exact isWeaklyRegular_cons_of_smul_eq_self (fun m => ha m Submodule.mem_top) _
  calc (n : ℕ∞) ≤ ((List.replicate (n + 1) a).length : ℕ∞) := by simp
    _ ≤ _ := le_iSup₂ (f := fun rs (_ : rs ∈ _) => (rs.length : ℕ∞)) _ hmem

/-- The `I`-depth of a finite `R`-module `M` is the supremum of the lengths of the sequences
`f₁, …, f_r ∈ I` such that `fᵢ` is a nonzerodivisor on `M/(f₁, …, f_{i-1})M`; that is, the
nonvanishing requirement `M/(f₁, …, f_r)M ≠ 0` on regular sequences and the case distinction
`I • M = M` in the definition of the depth may be dropped together. -/
@[stacks 0AUI, ega "0 16.4.5" "more general"]
public theorem _root_.Module.depth_eq_iSup_isWeaklyRegular_length (R : Type*) [CommRing R]
    (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.depth R I M =
      ⨆ rs ∈ {rs : List R | (∀ r ∈ rs, r ∈ I) ∧ RingTheory.Sequence.IsWeaklyRegular M rs},
        (rs.length : ℕ∞) := by
  rw [Module.depth]
  split_ifs with h
  · exact (iSup_isWeaklyRegular_length_eq_top_of_smul_top_eq_top I h).symm
  · exact congrArg (fun S : Set (List R) => ⨆ rs ∈ S, (rs.length : ℕ∞))
      (Set.ext fun _ => and_congr_right (isRegular_iff_isWeaklyRegular_of_smul_top_ne_top h))

end DCAG.Depth.WeaklyRegularLength

end

namespace Module

end Module

@[expose] public section

namespace DCAG.Depth.ModNonzerodivisor

open Ideal IsLocalRing Module Pointwise RingTheory.Sequence

section Depth

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] (I : Ideal R)
  [Module.Finite R M]

/-- A weakly `M`-regular sequence with all terms in `I` has length at most `depth_I(M)`. -/
public theorem length_le_depth_of_isWeaklyRegular {rs : List R}
    (hmem : ∀ r ∈ rs, r ∈ I) (hreg : IsWeaklyRegular M rs) : (rs.length : ℕ∞) ≤ depth R I M :=
  Module.depth_eq_iSup_isWeaklyRegular_length R I M ▸
    le_biSup (fun l : List R => (l.length : ℕ∞)) (show rs ∈ _ from ⟨hmem, hreg⟩)

/-- Conversely, a bound on the lengths of all weakly `M`-regular sequences in `I` bounds
`depth_I(M)`, which is their supremum. -/
public theorem depth_le_of_forall_isWeaklyRegular_length_le {d : ℕ∞}
    (h : ∀ rs : List R, (∀ r ∈ rs, r ∈ I) → IsWeaklyRegular M rs → (rs.length : ℕ∞) ≤ d) :
    depth R I M ≤ d :=
  Module.depth_eq_iSup_isWeaklyRegular_length R I M ▸ iSup₂_le fun rs hrs => h rs hrs.1 hrs.2

/-- A module of nonzero `I`-depth admits a nonzerodivisor in `I`: the first term of a weakly
regular sequence in `I` of positive length. -/
public theorem exists_mem_isSMulRegular_of_depth_ne_zero (h : depth R I M ≠ 0) :
    ∃ x ∈ I, IsSMulRegular M x := by
  by_contra hc
  refine h (le_zero_iff.mp (depth_le_of_forall_isWeaklyRegular_length_le I ?_))
  rintro (_ | ⟨a, t⟩) hmem hreg
  · simp
  · exact absurd ((isWeaklyRegular_cons_iff M a t).mp hreg).1 fun hx =>
      hc ⟨a, hmem a (List.mem_cons_self ..), hx⟩

omit [Module.Finite R M] in
/-- A module with `I • M ≠ M` is nonzero. -/
private theorem nontrivial_of_smul_top_ne_top (h : I • (⊤ : Submodule R M) ≠ ⊤) :
    Nontrivial M :=
  (subsingleton_or_nontrivial M).resolve_left fun _ => h (Subsingleton.elim _ _)

omit [Module.Finite R M] in
/-- For `x ∈ I`, the quotient `M/xM` absorbs `I` exactly when `M` does: `M/xM` is the quotient by
a submodule of `IM`. -/
private theorem smul_top_quotSMulTop_eq_top_iff {x : R} (hx : x ∈ I) :
    I • (⊤ : Submodule R (QuotSMulTop x M)) = ⊤ ↔ I • (⊤ : Submodule R M) = ⊤ := by
  have hxle : x • (⊤ : Submodule R M) ≤ I • ⊤ := by
    rw [← Submodule.ideal_span_singleton_smul]
    exact Submodule.smul_mono_left (by simpa using hx)
  have hmap : Submodule.map (x • (⊤ : Submodule R M)).mkQ (I • ⊤)
      = I • (⊤ : Submodule R (QuotSMulTop x M)) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  rw [← hmap, LinearMap.map_eq_top_iff (Submodule.range_mkQ _), Submodule.ker_mkQ,
    sup_eq_left.mpr hxle]

end Depth

section Finiteness

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]
  [Module.Finite R M]

/-- The depth of a nonzero finite module over a Noetherian local ring is finite: it is at most the
dimension of the support (Stacks 00LK), hence at most the Krull dimension of the ring, which is
finite by Krull's height theorem. -/
private theorem depth_maximalIdeal_ne_top [IsLocalRing R] [Nontrivial M] :
    depth R (maximalIdeal R) M ≠ ⊤ := fun h =>
  ringKrullDim_ne_top (R := R) <| top_le_iff.mp <|
    calc (⊤ : WithBot ℕ∞) = ((depth R (maximalIdeal R) M : ℕ∞) : WithBot ℕ∞) := by simp [h]
      _ ≤ supportDim R M := Module.depth_le_supportDim R _ M fun hm =>
          Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
            (maximalIdeal_le_jacobson _) hm.symm
      _ ≤ ringKrullDim R := Module.supportDim_le_ringKrullDim R M

omit [IsNoetherianRing R] [Module.Finite R M] in
/-- If `I • M ≠ M` then `I` and the annihilator of `M` generate a proper ideal: otherwise
`1 = a + b` with `a ∈ I` and `bM = 0` exhibits every element of `M` in `IM`. -/
private theorem sup_annihilator_ne_top {I : Ideal R} (h : I • (⊤ : Submodule R M) ≠ ⊤) :
    I ⊔ Module.annihilator R M ≠ ⊤ := by
  intro htop
  refine h (top_le_iff.mp fun m _ => ?_)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (htop.ge (Submodule.mem_top (x := (1 : R))))
  have hm : a • m = m := by
    rw [← add_zero (a • m), ← Module.mem_annihilator.mp hb m, ← add_smul, hab, one_smul]
  exact hm ▸ Submodule.smul_mem_smul ha Submodule.mem_top

omit [IsNoetherianRing R] in
/-- Localizing at a prime `𝔭 ⊇ I` does not decrease the depth: a weakly `M`-regular sequence in
`I` localizes to a weakly `M_𝔭`-regular sequence in `𝔭R_𝔭`. -/
private theorem depth_le_depth_localizedModule {I p : Ideal R} [p.IsPrime] (hIp : I ≤ p) :
    depth R I M ≤ depth (Localization.AtPrime p) (maximalIdeal (Localization.AtPrime p))
      (LocalizedModule p.primeCompl M) := by
  refine depth_le_of_forall_isWeaklyRegular_length_le I fun rs hmem hreg => ?_
  have hmem' : ∀ r ∈ rs.map (algebraMap R (Localization.AtPrime p)),
      r ∈ maximalIdeal (Localization.AtPrime p) := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p a).mpr (hIp (hmem a ha))
  simpa using length_le_depth_of_isWeaklyRegular _ hmem'
    (IsWeaklyRegular.of_isLocalizedModule _ p.primeCompl
      (LocalizedModule.mkLinearMap p.primeCompl M) hreg)

/-- The `I`-depth of a finite module `M` with `I • M ≠ M` is finite: a maximal ideal `𝔭` above
`I` and `Ann(M)` puts `M_𝔭` in the support, and the depth of `M_𝔭` is finite. -/
private theorem depth_ne_top (I : Ideal R) (hIM : I • (⊤ : Submodule R M) ≠ ⊤) :
    depth R I M ≠ ⊤ := by
  obtain ⟨p, hpmax, hple⟩ := Ideal.exists_le_maximal _ (sup_annihilator_ne_top hIM)
  have : p.IsPrime := hpmax.isPrime
  have : Nontrivial (LocalizedModule p.primeCompl M) :=
    Module.mem_support_iff_of_finite (p := ⟨p, hpmax.isPrime⟩).mpr (le_sup_right.trans hple)
  have : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ ‹_›
  exact fun h => depth_maximalIdeal_ne_top
    (top_le_iff.mp (h ▸ depth_le_depth_localizedModule (le_sup_left.trans hple)))

end Finiteness

section PartOne

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]
  [Module.Finite R M] (I : Ideal R) {x : R}

omit [IsNoetherianRing R] in
/-- The depth drops by at least one: prepending a nonzerodivisor `x ∈ I` to a weakly
`M/xM`-regular sequence in `I` gives a weakly `M`-regular sequence in `I` one longer, and `x`
alone already shows `1 ≤ depth_I(M)`. -/
private theorem depth_quotSMulTop_add_one_le (hx : x ∈ I) (hreg : IsSMulRegular M x) :
    depth R I (QuotSMulTop x M) + 1 ≤ depth R I M := by
  have h1 : (1 : ℕ∞) ≤ depth R I M := by
    simpa using length_le_depth_of_isWeaklyRegular I (rs := [x]) (by simpa using hx)
      ((isWeaklyRegular_singleton_iff M x).mpr hreg)
  have h2 : depth R I (QuotSMulTop x M) ≤ depth R I M - 1 :=
    depth_le_of_forall_isWeaklyRegular_length_le I fun rs hmem hrs =>
      ENat.le_sub_of_add_le_right ENat.one_ne_top <| by
        simpa using length_le_depth_of_isWeaklyRegular I (rs := x :: rs)
          (List.forall_mem_cons.mpr ⟨hx, hmem⟩) (IsWeaklyRegular.cons hreg hrs)
  calc depth R I (QuotSMulTop x M) + 1 ≤ depth R I M - 1 + 1 := add_le_add h2 le_rfl
    _ = depth R I M := tsub_add_cancel_of_le h1

/-- The depth drops by at most one: the short exact sequence `0 → M →(x·) M → M/xM → 0` and
Stacks 00LX. -/
private theorem depth_le_depth_quotSMulTop_add_one (hreg : IsSMulRegular M x) :
    depth R I M ≤ depth R I (QuotSMulTop x M) + 1 := by
  have h := (Module.min_depth_le_depth_of_exact I (LinearMap.exact_lsmul_mkQ_smul_top M x) hreg
    (Submodule.mkQ_surjective _)).2.1
  rw [min_eq_right tsub_le_self] at h
  exact tsub_le_iff_right.mp h

/-- **Stacks 090R(1).** Dividing a finite module by a nonzerodivisor in `I` drops the `I`-depth
by exactly one. -/
private theorem depth_quotSMulTop_succ_eq (hx : x ∈ I) (hreg : IsSMulRegular M x) :
    depth R I (QuotSMulTop x M) + 1 = depth R I M :=
  le_antisymm (depth_quotSMulTop_add_one_le I hx hreg) (depth_le_depth_quotSMulTop_add_one I hreg)

end PartOne

section PartTwo

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)

/-- The `I`-depth of a finite module `M` with `I • M ≠ M` is attained by an `M`-regular sequence
with all terms in `I`. The module varies along the induction on the depth, so it is quantified
inside. -/
private theorem exists_isRegular_length_eq (k : ℕ) : ∀ (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M], I • (⊤ : Submodule R M) ≠ ⊤ → depth R I M = (k : ℕ∞) →
    ∃ ss : List R, (∀ s ∈ ss, s ∈ I) ∧ IsRegular M ss ∧ ss.length = k := by
  induction k with
  | zero =>
    intro M _ _ _ hIM _
    have := nontrivial_of_smul_top_ne_top I hIM
    exact ⟨[], by simp, IsRegular.nil R M, rfl⟩
  | succ k ih =>
    intro M _ _ _ hIM hd
    obtain ⟨x, hxI, hxreg⟩ := exists_mem_isSMulRegular_of_depth_ne_zero I (by rw [hd]; simp)
    have hd' : depth R I (QuotSMulTop x M) + 1 = (k : ℕ∞) + 1 := by
      rw [depth_quotSMulTop_succ_eq I hxI hxreg, hd, Nat.cast_add, Nat.cast_one]
    obtain ⟨ss, hmem, hreg, hlen⟩ :=
      ih (QuotSMulTop x M) ((smul_top_quotSMulTop_eq_top_iff I hxI).not.mpr hIM)
        (WithTop.add_right_cancel ENat.one_ne_top hd')
    exact ⟨x :: ss, List.forall_mem_cons.mpr ⟨hxI, hmem⟩, IsRegular.cons hxreg hreg,
      by simp [hlen]⟩

/-- **Stacks 090R(2).** An `M`-regular sequence with all terms in `I` extends to one of length
`depth_I(M)`, by induction along the given sequence. -/
private theorem exists_isRegular_append : ∀ (rs : List R) (M : Type v) [AddCommGroup M]
    [Module R M] [Module.Finite R M], I • (⊤ : Submodule R M) ≠ ⊤ → (∀ r ∈ rs, r ∈ I) →
    IsRegular M rs → ∃ ss : List R, (∀ s ∈ ss, s ∈ I) ∧ IsRegular M (rs ++ ss) ∧
      ((rs ++ ss).length : ℕ∞) = depth R I M := by
  intro rs
  induction rs with
  | nil =>
    intro M _ _ _ hIM _ _
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (depth_ne_top I hIM)
    obtain ⟨ss, hmem, hreg, hlen⟩ := exists_isRegular_length_eq I k M hIM hk.symm
    exact ⟨ss, hmem, by simpa using hreg, by simp [hlen, hk]⟩
  | cons x t ih =>
    intro M _ _ _ hIM hmem hreg
    rw [isRegular_cons_iff] at hreg
    have hxI : x ∈ I := hmem x (List.mem_cons_self ..)
    obtain ⟨ss, hss, hreg', hlen⟩ := ih (QuotSMulTop x M)
      ((smul_top_quotSMulTop_eq_top_iff I hxI).not.mpr hIM)
      (fun r hr => hmem r (List.mem_cons_of_mem _ hr)) hreg.2
    refine ⟨ss, hss, IsRegular.cons hreg.1 hreg', ?_⟩
    rw [List.cons_append, List.length_cons, Nat.cast_add, Nat.cast_one, hlen,
      depth_quotSMulTop_succ_eq I hxI hreg.1]

end PartTwo

/-- **Depth drops by one modulo a nonzerodivisor, and regular sequences extend to length equal
to the depth.** Let `R` be a Noetherian ring, `I ⊆ R` an ideal and `M` a finite `R`-module.

1. If `x ∈ I` is a nonzerodivisor on `M`, then `depth_I(M/xM) + 1 = depth_I(M)`.
2. If `I • M ≠ M`, then every `M`-regular sequence `rs` with all terms in `I` extends to an
   `M`-regular sequence `rs ++ ss` with all terms in `I` and `(rs ++ ss).length = depth_I(M)`.

The source states this for `I` the maximal ideal of a Noetherian local ring and `M` nonzero,
and writes (1) as `depth(M/xM) = depth(M) - 1`; the equality with `+ 1` on the left is the
sharper form in `ℕ∞`, where subtraction is truncated. -/
@[stacks 090R "Stated for an arbitrary ideal of a Noetherian ring; `M` nonzero is used only as \
  `I • M ≠ M`, and only by part (2), so both parameters are bound inside the conclusion.",
  sga "2 III 2.6",
  stacks 0BUW]
public theorem _root_.Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append {R : Type*}
    [CommRing R] [IsNoetherianRing R] (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (∀ x ∈ I, IsSMulRegular M x → depth R I (QuotSMulTop x M) + 1 = depth R I M) ∧
      (I • (⊤ : Submodule R M) ≠ ⊤ → ∀ rs : List R, (∀ r ∈ rs, r ∈ I) →
        RingTheory.Sequence.IsRegular M rs →
          ∃ ss : List R, (∀ s ∈ ss, s ∈ I) ∧ RingTheory.Sequence.IsRegular M (rs ++ ss) ∧
            ((rs ++ ss).length : ℕ∞) = depth R I M) :=
  ⟨fun _ hx hreg => depth_quotSMulTop_succ_eq I hx hreg,
    fun hIM rs hmem hreg => exists_isRegular_append I rs M hIM hmem hreg⟩

end DCAG.Depth.ModNonzerodivisor

end

@[expose] public section

namespace Module

end Module

end

@[expose] public section

namespace DCAG.Depth.AssociatedPrimeBound

open Ideal IsLocalRing Module RingTheory.Sequence

section

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A module with an associated prime is nonzero: a zero module has no associated primes. -/
private theorem nontrivial_of_mem_associatedPrimes {p : Ideal R}
    (hp : p ∈ associatedPrimes R M) : Nontrivial M := by
  rcases subsingleton_or_nontrivial M with _ | hn
  · simp [associatedPrimes.eq_empty_of_subsingleton] at hp
  · exact hn

/-- The depth of a nonzero finite module over a Noetherian local ring is attained: it is the
length of some `M`-regular sequence with all terms in the maximal ideal. In particular it is
finite. -/
@[ega "0 16.5.9" "special case", sga "2 III 2.6" "special case"]
private theorem exists_isRegular_length_eq_depth [IsNoetherianRing R] [IsLocalRing R]
    [Module.Finite R M] [Nontrivial M] :
    ∃ rs : List R, (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ IsRegular M rs ∧
      (rs.length : ℕ∞) = depth R (maximalIdeal R) M := by
  obtain ⟨rs, hmem, hreg, hlen⟩ :=
    (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append (maximalIdeal R) M).2
      (Module.maximalIdeal_smul_top_ne_top _) [] (by simp) (IsRegular.nil R M)
  rw [List.nil_append] at hreg hlen
  exact ⟨rs, hmem, hreg, hlen⟩

/-- An element that is a nonzerodivisor on `M` lies in no associated prime of `M`. -/
private theorem notMem_of_isSMulRegular [IsNoetherianRing R] {x : R} (hx : IsSMulRegular M x)
    {p : Ideal R} (hp : p ∈ associatedPrimes R M) : x ∉ p := fun hxp => by
  have hmem : x ∈ ⋃ q ∈ associatedPrimes R M, (q : Set R) := Set.mem_biUnion hp hxp
  rw [biUnion_associatedPrimes_eq_compl_regular] at hmem
  exact hmem hx

/-- **The descent step of Stacks 0BK4.** Let `𝔭` be an associated prime of a finite module `M` of
positive depth over a Noetherian local ring `(R, 𝔪)`. Then some `y ∈ 𝔪` and some prime `𝔮`
*strictly above* `𝔭` satisfy `𝔮 ∈ Ass(M/yM)` and `depth_𝔪(M/yM) + 1 = depth_𝔪(M)`.

This carries the whole content of the induction of Stacks 0BK4: positive depth provides a
nonzerodivisor `x ∈ 𝔪` on `M`, which then avoids `𝔭` because an associated prime consists of
zerodivisors; any prime `𝔮` minimal over `𝔭 + (x)` — one exists since `𝔭 + (x) ≤ 𝔪` — contains
`x` and hence is strictly above `𝔭`, and is associated to `M/xᵏM` for some `k ≥ 1` by Stacks
0CN5, a module whose depth is one less by Stacks 090R(1). The witness is `y = xᵏ`. -/
private theorem exists_lt_mem_associatedPrimes_quotSMulTop [IsNoetherianRing R] [IsLocalRing R]
    [Module.Finite R M] {p : Ideal R} (hp : p ∈ associatedPrimes R M)
    (hd : 1 ≤ depth R (maximalIdeal R) M) :
    ∃ (q : Ideal R) (y : R), p < q ∧ q ∈ associatedPrimes R (QuotSMulTop y M) ∧
      depth R (maximalIdeal R) (QuotSMulTop y M) + 1 = depth R (maximalIdeal R) M := by
  obtain ⟨x, hxm, hxreg⟩ := DCAG.Depth.ModNonzerodivisor.exists_mem_isSMulRegular_of_depth_ne_zero
    (maximalIdeal R) (M := M) (zero_lt_one.trans_le hd).ne'
  obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le (J := maximalIdeal R)
    (sup_le (le_maximalIdeal hp.isPrime.ne_top) ((Ideal.span_singleton_le_iff_mem _).mpr hxm))
  obtain ⟨k, hk, hqass⟩ :=
    exists_mem_associatedPrimes_quotSMulTop_pow_of_mem_minimalPrimes x hp hq
  refine ⟨q, x ^ k, lt_of_le_of_ne (le_sup_left.trans hq.1.2) ?_, hqass,
    (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append (maximalIdeal R) M).1
      _ (Ideal.pow_mem_of_mem _ hxm k hk) (hxreg.pow k)⟩
  exact fun hpq => notMem_of_isSMulRegular hxreg hp
    (hpq ▸ hq.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)))

end

/-- **The induction of Stacks 0BK4, over a fixed ring.** If `n ≤ depth_𝔪(M)`, then every
associated prime `𝔭` of `M` has at least `n` primes strictly above it, i.e.
`n ≤ coheight 𝔭`. The module varies along the induction, `M` being replaced by `M/yM`, so it is
quantified over inside, while the ring stays fixed. -/
private theorem le_coheight_of_le_depth {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (n : ℕ) :
    ∀ (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] (p : Ideal R)
      (hp : p ∈ associatedPrimes R M), (n : ℕ∞) ≤ depth R (maximalIdeal R) M →
      (n : ℕ∞) ≤ Order.coheight (⟨p, hp.isPrime⟩ : PrimeSpectrum R) := by
  induction n with
  | zero =>
    intro M _ _ _ p hp _
    simp
  | succ n ih =>
    intro M _ _ _ p hp hd
    obtain ⟨q, y, hpq, hqass, hdrop⟩ := exists_lt_mem_associatedPrimes_quotSMulTop hp
      (le_trans (by simp) hd)
    have hn : (n : ℕ∞) ≤ depth R (maximalIdeal R) (QuotSMulTop y M) := by
      rw [← hdrop] at hd
      push_cast at hd
      exact (WithTop.add_le_add_iff_right (z := (1 : ℕ∞)) ENat.one_ne_top).mp hd
    calc ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := Nat.cast_add_one n
      _ ≤ Order.coheight (⟨q, hqass.isPrime⟩ : PrimeSpectrum R) + 1 :=
        add_le_add (ih _ q hqass hn) le_rfl
      _ ≤ Order.coheight (⟨p, hp.isPrime⟩ : PrimeSpectrum R) :=
        Order.coheight_add_one_le (PrimeSpectrum.asIdeal_lt_asIdeal _ _ |>.mp hpq)

/-- **Stacks 0BK4**. Let `(R, 𝔪)` be a Noetherian local ring and `M` a finite `R`-module. If `𝔭`
is an associated prime of `M`, then `depth(M) ≤ dim(R/𝔭)`, the depth being taken along `𝔪`.

The source states this as `dim(R/𝔭) ≥ depth(M)`. -/
@[stacks 0BK4, ega "0 16.4.6" "(iii), first inequality"]
public theorem _root_.Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes {R : Type*}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Finite R M] {p : Ideal R}
    (hp : p ∈ associatedPrimes R M) :
    (Module.depth R (IsLocalRing.maximalIdeal R) M : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p) := by
  have : Nontrivial M := nontrivial_of_mem_associatedPrimes hp
  have : p.IsPrime := hp.isPrime
  obtain ⟨rs, -, -, hlen⟩ := exists_isRegular_length_eq_depth (R := R) (M := M)
  rw [← hlen, ← coheight_eq_ringKrullDim_quotient ⟨p, hp.isPrime⟩]
  exact_mod_cast le_coheight_of_le_depth rs.length M p hp hlen.le

end DCAG.Depth.AssociatedPrimeBound

end

namespace Module

end Module
