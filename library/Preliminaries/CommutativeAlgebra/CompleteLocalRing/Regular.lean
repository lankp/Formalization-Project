/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteLocalRing/Regular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.MvPowerSeries.Inverse

public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.CoefficientRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.RegularSubring
public import Preliminaries.CommutativeAlgebra.MvPowerSeries.RegularLocal
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Complete regular local rings

## Main results

* `MvPowerSeries.ringKrullDim_le`: a power series ring in `n` variables over a field has dimension
  at most `n`.
* `MvPowerSeries.natCast_le_ringKrullDim`: it has dimension at least `n`.
* `IsRegularLocalRing.nonempty_ringEquiv_and_algEquiv_mvPowerSeries`: a complete regular local ring
  that contains a field is a power series ring over its residue field.

## References

* [Stacks Project, Tag 0C0S](https://stacks.math.columbia.edu/tag/0C0S)
-/

@[expose] public section

universe u v w

namespace DCAG.CompleteLocalRing.PowerSeriesRing

open IsLocalRing MvPowerSeries

/-- The maximal ideal of a power series ring in finitely many variables over a field is generated
by the variables. This is the multivariate `PowerSeries.maximalIdeal_eq_span_X`. -/
private theorem maximalIdeal_eq_span_range_X (k : Type*) [Field k] (n : ℕ) :
    maximalIdeal (MvPowerSeries (Fin n) k) =
      Ideal.span (Set.range (X : Fin n → MvPowerSeries (Fin n) k)) := by
  rw [MvPowerSeries.span_X_eq_ker_constantCoeff,
    IsLocalRing.ker_eq_maximalIdeal (constantCoeff : MvPowerSeries (Fin n) k →+* k)
      fun c => ⟨C c, by simp⟩]

/-- The Krull dimension of a power series ring in `n` variables over a field is at most `n`. -/
@[ega "0 17.1.4" "(iii)"]
private theorem ringKrullDim_mvPowerSeries_le (k : Type*) [Field k] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) k) ≤ (n : WithBot ℕ∞) := by
  have h : (maximalIdeal (MvPowerSeries (Fin n) k)).spanFinrank ≤ n := by
    rw [maximalIdeal_eq_span_range_X]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    simpa [← Set.image_univ] using
      Set.ncard_image_le (f := (X : Fin n → MvPowerSeries (Fin n) k)) Set.finite_univ
  exact (ringKrullDim_le_spanFinrank_maximalIdeal _).trans (by exact_mod_cast h)

/-- A surjection out of a ring without zero divisors onto a ring of at least the same Krull
dimension is injective, provided the source has dimension at most that: a nonzero element of the
kernel would cut the dimension of the source strictly, leaving no room for the target. -/
private theorem injective_of_ringKrullDim_le {A B : Type*} [CommRing A] [NoZeroDivisors A]
    [CommRing B] {n : ℕ} (F : A →+* B) (hF : Function.Surjective F)
    (hA : ringKrullDim A ≤ (n : WithBot ℕ∞)) (hB : (n : WithBot ℕ∞) ≤ ringKrullDim B) :
    Function.Injective F := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hr0
  have hle : Ideal.span {r} ≤ RingHom.ker F := Ideal.span_le.2 (by simpa using hr)
  have hquot : (n : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ Ideal.span {r}) := by
    refine hB.trans ?_
    rw [← ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hF)]
    exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle)
      (Ideal.Quotient.factor_surjective hle)
  have hcontra : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
    push_cast
    calc (n : WithBot ℕ∞) + 1 ≤ ringKrullDim (A ⧸ Ideal.span {r}) + 1 := by gcongr
      _ ≤ ringKrullDim A :=
          ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hr0)
      _ ≤ (n : WithBot ℕ∞) := hA
  rw [Nat.cast_le] at hcontra
  omega

/-- A finitely generated submodule is spanned by the range of a family indexed by
`Fin p.spanFinrank`. Mathlib's `Submodule.fg_iff_exists_fin_generating_family` leaves the index
count unspecified and `Submodule.FG.exists_span_finset_card_eq_spanFinrank` produces a `Finset`. -/
theorem exists_fin_generating_family {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {p : Submodule R M} (hp : p.FG) {n : ℕ} (hn : p.spanFinrank = n) :
    ∃ y : Fin n → M, Submodule.span R (Set.range y) = p := by
  obtain ⟨s, hcard, hspan⟩ := hp.exists_span_finset_card_eq_spanFinrank
  let e : Fin n ≃ {x // x ∈ s} := (finCongr (hcard.trans hn).symm).trans s.equivFin.symm
  refine ⟨fun i => (e i : M), ?_⟩
  have hrange : Set.range (fun i => ((e i : M))) = (s : Set M) := by
    ext x
    refine ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  rw [hrange]
  exact hspan

/-- Part (2) of Stacks 0C0S, which is also the whole content of part (1): a complete regular
local ring `R` of embedding dimension `d` over a field `k` mapping isomorphically onto its
residue field is the power series ring `k[[x_1, …, x_d]]` as a `k`-algebra. -/
@[ega "0 19.6.4" "special case"]
private theorem nonempty_algEquiv_mvPowerSeries (R : Type u) [CommRing R] [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (d : ℕ)
    (hd : Module.finrank (ResidueField R) (CotangentSpace R) = d)
    (k : Type v) [Field k] [Algebra k R]
    (hk : Function.Bijective ((residue R).comp (algebraMap k R))) :
    Nonempty (R ≃ₐ[k] MvPowerSeries (Fin d) k) := by
  obtain ⟨y, hy⟩ := exists_fin_generating_family (IsNoetherian.noetherian (maximalIdeal R))
    (by rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hd])
  obtain ⟨F, hFsurj, -, hFC⟩ :=
    DCAG.CompleteLocalRing.CohenStructure.exists_surjective_eval₂Hom (maximalIdeal R) y hy
      (algebraMap k R) hk.2
  have hinj : Function.Injective F :=
    injective_of_ringKrullDim_le F hFsurj (ringKrullDim_mvPowerSeries_le k d)
      (by rw [← hd]; exact ((IsRegularLocalRing.iff_finrank_cotangentSpace R).1 ‹_›).le)
  refine ⟨(AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective F ⟨hinj, hFsurj⟩) ?_).symm⟩
  intro c
  change F (algebraMap k (MvPowerSeries (Fin d) k) c) = algebraMap k R c
  simpa [MvPowerSeries.algebraMap_apply] using hFC c

/-- A complete local ring containing a field has a coefficient field: a ring map from its residue
field splitting the residue map. By the Cohen structure theorem the coefficient ring `Λ` of `R`
has maximal ideal generated by the residue characteristic, which vanishes in `R` because `R`
contains a field; so `Λ` is a field mapping isomorphically onto the residue field. -/
private theorem exists_ringHom_residue_comp_eq_id (R : Type u) [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (F : Type v) [Field F] [Algebra F R] :
    ∃ f : ResidueField R →+* R, (residue R).comp f = RingHom.id (ResidueField R) := by
  obtain ⟨Λ, hΛ⟩ :=
    (IsLocalRing.exists_isCoefficientRing_and_exists_surjective_mvPowerSeries R).1
  have := hΛ.isLocalHom
  -- the residue characteristic vanishes in `R`, because `R` contains a field
  let _ : Algebra F (ResidueField R) := ((residue R).comp (algebraMap F R)).toAlgebra
  have : CharP (ResidueField R) (ringChar F) :=
    charP_of_injective_algebraMap
      (RingHom.injective (algebraMap F (ResidueField R))) (ringChar F)
  have hchar : (ringChar (ResidueField R) : R) = 0 := by
    rw [CharP.eq (ResidueField R) (ringChar.charP (ResidueField R)) ‹_›,
      ← map_natCast (algebraMap F R) (ringChar F), ringChar.Nat.cast_ringChar, map_zero]
  -- hence the coefficient ring is a field
  have hbot : maximalIdeal Λ.toSubring = ⊥ := by
    rw [← IsLocalRing.maximalIdeal_comap Λ.toSubring.subtype,
      hΛ.comap_maximalIdeal_eq_span_ringChar, Ideal.span_singleton_eq_bot]
    exact Subtype.ext (by push_cast; exact hchar)
  let _ : Field Λ.toSubring := (isField_iff_maximalIdeal_eq.2 hbot).toField
  -- and it maps isomorphically onto the residue field of `R`, so its inverse splits `R → R/𝔪`
  have hbij : Function.Bijective ((residue R).comp Λ.toSubring.subtype) := by
    refine ⟨RingHom.injective _, fun y => ?_⟩
    obtain ⟨x, hx⟩ := hΛ.residueField_map_surjective y
    obtain ⟨z, hz⟩ : ∃ z, residue Λ.toSubring z = x := Ideal.Quotient.mk_surjective x
    exact ⟨z, by rw [RingHom.comp_apply, ← ResidueField.map_residue Λ.toSubring.subtype z, hz, hx]⟩
  exact ⟨Λ.toSubring.subtype.comp (RingEquiv.ofBijective _ hbij).symm.toRingHom,
    RingHom.ext fun x => (RingEquiv.ofBijective _ hbij).apply_symm_apply x⟩

/-- Part (1) of Stacks 0C0S: a complete regular local ring containing a field has a coefficient
field, namely its own residue field, so part (2) applies to it. -/
@[ega "0 19.6.4" "c ⇒ b' for complete A",
  ega "0 19.8.8" "(i), special case",
  sga "2 IV 5.5" "partial"]
private theorem nonempty_ringEquiv_mvPowerSeries (R : Type u) [CommRing R] [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (d : ℕ)
    (hd : Module.finrank (ResidueField R) (CotangentSpace R) = d)
    (F : Type v) [Field F] [Algebra F R] :
    Nonempty (R ≃+* MvPowerSeries (Fin d) (ResidueField R)) := by
  obtain ⟨f, hf⟩ := exists_ringHom_residue_comp_eq_id R F
  let _ : Algebra (ResidueField R) R := f.toAlgebra
  obtain ⟨φ⟩ := nonempty_algEquiv_mvPowerSeries R d hd (ResidueField R)
    (by rw [show (residue R).comp (algebraMap (ResidueField R) R) = RingHom.id _ from hf]
        exact Function.bijective_id)
  exact ⟨φ.toRingEquiv⟩

end DCAG.CompleteLocalRing.PowerSeriesRing

@[expose] public section

open IsLocalRing

/-- The maximal ideal of a power series ring in finitely many variables over a field is generated
by the variables. This is the multivariate `PowerSeries.maximalIdeal_eq_span_X`. -/
public theorem MvPowerSeries.maximalIdeal_eq_span_range_X (k : Type*) [Field k] (n : ℕ) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) k) =
      Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) k)) :=
  DCAG.CompleteLocalRing.PowerSeriesRing.maximalIdeal_eq_span_range_X k n

/-- The Krull dimension of a power series ring in `n` variables over a field is at most `n`: its
maximal ideal is generated by the `n` variables. -/
@[ega "0 17.1.4" "(iii)"]
public theorem MvPowerSeries.ringKrullDim_le (k : Type*) [Field k] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) k) ≤ (n : WithBot ℕ∞) :=
  DCAG.CompleteLocalRing.PowerSeriesRing.ringKrullDim_mvPowerSeries_le k n

/-- The Krull dimension of a power series ring in `n` variables over a field is at least `n`:
each further variable adds one, by `ringKrullDim_succ_le_ringKrullDim_powerseries`. -/
@[ega "0 17.1.4" "(iii)"]
public theorem MvPowerSeries.natCast_le_ringKrullDim (k : Type*) [Field k] (n : ℕ) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) k) := by
  induction n with
  | zero => exact zero_le_ringKrullDim_iff_nontrivial.mpr inferInstance
  | succ n ih =>
    calc ((n + 1 : ℕ) : WithBot ℕ∞) = (n : WithBot ℕ∞) + 1 := by norm_num
      _ ≤ ringKrullDim (MvPowerSeries (Fin n) k) + 1 := by gcongr
      _ ≤ ringKrullDim (PowerSeries (MvPowerSeries (Fin n) k)) :=
          ringKrullDim_succ_le_ringKrullDim_powerseries
      _ = ringKrullDim (MvPowerSeries (Fin (n + 1)) k) :=
          (ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv k n).toRingEquiv).symm

/-- Let `(R, 𝔪)` be a Noetherian complete local ring which is regular, and let `d` be its
embedding dimension `dim_{R/𝔪} 𝔪/𝔪²`, which equals `dim R`.
1. If `R` contains a field — equivalently `𝐅_p` or `𝐐` — then `R` is isomorphic to the power
   series ring in `d` variables over its residue field.
2. If `k` is a field and `k → R` is a ring map inducing an isomorphism `k → R/𝔪`, then `R` is
   isomorphic as a `k`-algebra to the power series ring in `d` variables over `k`.
(Stacks 0C0S) -/
@[stacks 0C0S "The source's Noetherian complete local regular ring is `IsRegularLocalRing R` \
  with `IsAdicComplete (maximalIdeal R) R`. `R` contains `𝐅_p` or `𝐐` iff it contains a field, \
  which is how the first part is hypothesized; the number of variables is pinned to the \
  embedding dimension, the `d` of the source's proof. The two parts are the two conjuncts, \
  each guarded by its own hypothesis.",
  ega "0 19.6.3" "a)⇒c), regular case",
  ega "0 19.6.5" "Â ≅ K[[T_1,...,T_n]]",
  ega "0 19.6.4" "special case",
  ega "0 19.8.8" "(i), special case"]
public theorem IsRegularLocalRing.nonempty_ringEquiv_and_algEquiv_mvPowerSeries (R : Type u)
    [CommRing R] [IsRegularLocalRing R] [IsAdicComplete (maximalIdeal R) R] (d : ℕ)
    (hd : Module.finrank (ResidueField R) (CotangentSpace R) = d) :
    (∀ (F : Type v) [Field F] [Algebra F R],
        Nonempty (R ≃+* MvPowerSeries (Fin d) (ResidueField R))) ∧
      (∀ (k : Type w) [Field k] [Algebra k R],
        Function.Bijective ((residue R).comp (algebraMap k R)) →
          Nonempty (R ≃ₐ[k] MvPowerSeries (Fin d) k)) :=
  ⟨fun F _ _ =>
      DCAG.CompleteLocalRing.PowerSeriesRing.nonempty_ringEquiv_mvPowerSeries R d hd F,
    fun k _ _ hk =>
      DCAG.CompleteLocalRing.PowerSeriesRing.nonempty_algEquiv_mvPowerSeries R d hd k hk⟩

end
