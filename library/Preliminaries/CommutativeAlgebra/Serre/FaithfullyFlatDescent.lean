/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Serre/FaithfullyFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent

public import Preliminaries.CommutativeAlgebra.Depth.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
import Preliminaries.CommutativeAlgebra.KrullDimension.QuotientHeight
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Faithfully flat descent of Serre's conditions

Let `R → S` be faithfully flat with `S` Noetherian.

## Main results

* `isNoetherianRing_and_min_le_depth_atPrime_of_faithfullyFlat`: `R` is Noetherian and satisfies
  `(S_k)` if `S` does.
* `isNoetherianRing_and_isRegularLocalRing_atPrime_of_faithfullyFlat`: the same for `(R_k)`.

## References

* [Stacks Project, Tag 00LK](https://stacks.math.columbia.edu/tag/00LK)
* [Stacks Project, Tag 00ON](https://stacks.math.columbia.edu/tag/00ON)
* [Stacks Project, Tag 0337](https://stacks.math.columbia.edu/tag/0337)
* [Stacks Project, Tag 033E](https://stacks.math.columbia.edu/tag/033E)
* [Stacks Project, Tag 0352](https://stacks.math.columbia.edu/tag/0352)
* [Stacks Project, Tag 0353](https://stacks.math.columbia.edu/tag/0353)
-/

@[expose] public section

universe u v

@[expose] public section

/-- A prime `q` minimal over an ideal `I` has height zero in `R ⧸ I`: by
`Ideal.minimalPrimes_eq_comap` it is the contraction of a minimal prime of `R ⧸ I`, and the
minimal primes are exactly the primes of height zero. -/
private theorem Ideal.height_map_quotient_mk_eq_zero_of_mem_minimalPrimes {R : Type u} [CommRing R]
    (I : Ideal R) {q : Ideal R} (hq : q ∈ I.minimalPrimes) :
    (q.map (Ideal.Quotient.mk I)).height = 0 := by
  rw [Ideal.minimalPrimes_eq_comap] at hq
  obtain ⟨Q, hQ, rfl⟩ := hq
  have : Q.IsPrime := hQ.1.1
  rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  exact Ideal.height_eq_zero_iff.mpr hQ

/-- If going-down holds for `R → S`, a prime `q` of `S` minimal over `pS` lies over `p`. Going
down produces a prime below `q` lying over `p`; it contains `pS`, so minimality identifies it
with `q`. -/
private theorem Ideal.liesOver_of_mem_minimalPrimes_map {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.HasGoingDown R S] (p : Ideal R) [p.IsPrime] (q : Ideal S)
    (hq : q ∈ (p.map (algebraMap R S)).minimalPrimes) : q.LiesOver p := by
  have : q.IsPrime := hq.1.1
  have : q.LiesOver (q.under R) := ⟨rfl⟩
  obtain ⟨P, hPq, hPp, hPo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := q.under R) q
    (Ideal.map_le_iff_le_comap.mp hq.1.2)
  exact le_antisymm hPq (hq.2 ⟨hPp, Ideal.map_le_iff_le_comap.mpr hPo.over.le⟩ hPq) ▸ hPo

/-- If going-down holds for a map of Noetherian rings `R → S`, a prime `q` of `S` minimal over
`pS` has the same height as `p`: in the dimension formula
`Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown` (Stacks 00ON) the fibre term is the
height of the image of `q` in `S ⧸ pS`, and that vanishes because `q` is minimal over `pS`. -/
private theorem Ideal.height_eq_of_mem_minimalPrimes_map {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] [Algebra R S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra.HasGoingDown R S] (p : Ideal R) [p.IsPrime] (q : Ideal S)
    (hq : q ∈ (p.map (algebraMap R S)).minimalPrimes) : q.height = p.height := by
  have : q.IsPrime := hq.1.1
  have : q.LiesOver p := Ideal.liesOver_of_mem_minimalPrimes_map p q hq
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q,
    Ideal.height_map_quotient_mk_eq_zero_of_mem_minimalPrimes _ hq, add_zero]

/-- Lemma 033E: if `R → S` is faithfully flat and `S` is Noetherian, then `R` is Noetherian. -/
private theorem isNoetherianRing_of_faithfullyFlat (R : Type u) (S : Type v) [CommRing R]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] [IsNoetherianRing S] :
    IsNoetherianRing R :=
  descent_noetherian (algebraMap R S) (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
    inferInstance

/-- **Over a faithfully flat map of Noetherian rings, every prime is the contraction of a prime of
the same height.** This is the source's choice of `q`: faithful flatness makes
`Spec S → Spec R` surjective, so some prime of `S` contains `pS`, and a prime `q` minimal over
`pS` inside it lies over `p` and has `p`'s height — the source's `q` corresponding to a minimal
prime of the fibre ring `S ⊗[R] κ(p)`, for which `𝔪_p S_q` is an ideal of definition. -/
private theorem Ideal.exists_isPrime_liesOver_height_eq_of_faithfullyFlat {R : Type u} (S : Type v)
    [CommRing R] [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] [IsNoetherianRing R]
    [IsNoetherianRing S] (p : Ideal R) [p.IsPrime] :
    ∃ q : Ideal S, q.IsPrime ∧ q.LiesOver p ∧ q.height = p.height := by
  obtain ⟨q₀, hq₀, hq₀o⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (A := R) (B := S) p
  obtain ⟨q, hq, -⟩ :=
    Ideal.exists_minimalPrimes_le (J := q₀) (Ideal.map_le_iff_le_comap.mpr hq₀o.over.le)
  exact ⟨q, hq.1.1, Ideal.liesOver_of_mem_minimalPrimes_map p q hq,
    Ideal.height_eq_of_mem_minimalPrimes_map p q hq⟩

namespace DCAG.Serre.DepthConditionDescent

open IsLocalRing

/-- A nonzero finite module with zero-dimensional support over a local ring has depth zero: by
Lemma 00LK its depth is at most `dim(Supp(M)) = 0`, the hypothesis `𝔪 • M ≠ M` of that lemma
being Nakayama's lemma. -/
@[ega "IV 5.7.3" "special case"]
private lemma Module.depth_eq_zero_of_supportDim_eq_zero {B : Type u} [CommRing B] [IsLocalRing B]
    (M : Type v) [AddCommGroup M] [Module B M] [Module.Finite B M] [Nontrivial M]
    (h : Module.supportDim B M = 0) : Module.depth B (maximalIdeal B) M = 0 := by
  have hle := Module.depth_le_supportDim B (maximalIdeal B) M
    (Ne.symm (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator (by
      rw [IsLocalRing.jacobson_eq_maximalIdeal _
        (Module.annihilator_eq_top_iff.not.mpr (not_subsingleton M))])))
  rw [h] at hle
  exact le_antisymm (by exact_mod_cast hle) zero_le

/-- **The fibre of a flat local homomorphism of Noetherian local rings of the same dimension is
zero-dimensional**: `dim(B/𝔪_A B) = 0`. This is the source's "`𝔪_A B` is an ideal of definition of
`B`", read off the dimension formula `dim(B) = dim(A) + dim(B/𝔪_A B)` (Stacks 00ON, stated for
heights) by cancelling `dim(A)`, which is legitimate because `𝔪_A` has finite height. -/
@[ega "IV 21.10.1" "partial"]
private lemma ringKrullDim_quotient_map_maximalIdeal_eq_zero_of_ringKrullDim_eq (A : Type u)
    (B : Type v) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hdim : ringKrullDim B = ringKrullDim A) :
    ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) = 0 := by
  have : (maximalIdeal B).LiesOver (maximalIdeal A) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap A B)).symm⟩
  have h00ON := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A)
    (maximalIdeal B)
  rw [show (maximalIdeal B).height = (maximalIdeal A).height by
    exact_mod_cast (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := B)).trans
      (hdim.trans (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)).symm)] at h00ON
  have hfib := WithTop.add_left_cancel (x := (maximalIdeal A).height)
    Ideal.height_ne_top_of_isPrime (h00ON.symm.trans (add_zero _).symm)
  rw [ringKrullDim_quotient_eq_height_map_maximalIdeal
    (IsLocalRing.map_maximalIdeal_lt_top (algebraMap A B)).ne, hfib]
  rfl

/-- **Depth is unchanged by a flat local homomorphism of the same dimension.** If `A → B` is a
flat local homomorphism of Noetherian local rings with `dim(B) = dim(A)`, then
`depth(B) = depth(A)`: the fibre `B/𝔪_A B` is zero-dimensional, hence of depth zero by Lemma 00LK,
so the fibre term of the additivity of depth (Stacks 0337) vanishes. -/
private lemma Module.depth_self_eq_of_flat_of_ringKrullDim_eq (A : Type u) (B : Type v) [CommRing A]
    [CommRing B] [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    (hdim : ringKrullDim B = ringKrullDim A) :
    Module.depth B (maximalIdeal B) B = Module.depth A (maximalIdeal A) A := by
  have : Nontrivial (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.map_maximalIdeal_lt_top (algebraMap A B)).ne
  rw [Module.depth_self_eq_depth_self_add_depth_quotient_map_maximalIdeal A B,
    Module.depth_eq_zero_of_supportDim_eq_zero (B ⧸ (maximalIdeal A).map (algebraMap A B))
      (by rw [Module.supportDim_quotient_eq_ringKrullDim,
        ringKrullDim_quotient_map_maximalIdeal_eq_zero_of_ringKrullDim_eq A B hdim]), add_zero]

/-- **Stacks Tag 0352.** Let `R → S` be a ring map. If it is faithfully flat and `S` is Noetherian
with property `(S_k)` — the depth of `S_𝔮` is at least `min{k, dim(S_𝔮)}` for every prime `𝔮` —
then `R` is Noetherian and has property `(S_k)`. The depth inequalities are read in
`WithBot ℕ∞`. -/
@[stacks 0352 "Property `(S_k)` is spelled out from Definition 031P as the inequality \
  `min{k, dim(R_𝔭)} ≤ depth(R_𝔭)` at every prime, with `Module.depth` (tag 00LI) along the \
  maximal ideal of `Localization.AtPrime 𝔭` and `ringKrullDim` for the dimension, as in tags \
  031Q and 031S, the inequality being read in `WithBot ℕ∞`; the ring map `R → S` is an \
  `Algebra R S` instance and its faithful flatness is `Module.FaithfullyFlat R S`.", ega "IV 6.4.1" "(i), affine E=O,F=O"]
public theorem _root_.isNoetherianRing_and_min_le_depth_atPrime_of_faithfullyFlat
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [IsNoetherianRing S] {k : ℕ}
    (hS : ∀ (q : Ideal S) [q.IsPrime],
      min (k : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime q)) ≤
        (Module.depth (Localization.AtPrime q)
          (IsLocalRing.maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) :
            WithBot ℕ∞)) :
    IsNoetherianRing R ∧
      ∀ (p : Ideal R) [p.IsPrime],
        min (k : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime p)) ≤
          (Module.depth (Localization.AtPrime p)
            (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) :
              WithBot ℕ∞) := by
  have hR := isNoetherianRing_of_faithfullyFlat R S
  refine ⟨hR, fun p _ => ?_⟩
  obtain ⟨q, _, _, hq⟩ := Ideal.exists_isPrime_liesOver_height_eq_of_faithfullyFlat S p
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  have hdim : ringKrullDim (Localization.AtPrime q) = ringKrullDim (Localization.AtPrime p) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q),
      IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), hq]
  rw [← hdim, ← Module.depth_self_eq_of_flat_of_ringKrullDim_eq (Localization.AtPrime p)
    (Localization.AtPrime q) hdim]
  exact hS q

end DCAG.Serre.DepthConditionDescent

end

@[expose] public section

end

@[expose] public section

namespace DCAG.Serre.RegularityDescent

/-- **Stacks Tag 0353.** Let `R → S` be a ring map. If it is faithfully flat and `S` is Noetherian
with property `(R_k)` — the local ring `S_𝔮` is regular for every prime `𝔮` of height at most `k`
— then `R` is Noetherian and has property `(R_k)`. The bound `k` ranges over `ℕ∞`, the value `⊤`
giving the descent of regularity itself (tag 07NG). -/
@[stacks 0353 "Property `(R_k)` is spelled out from Definition 031P as the implication \
  `height 𝔭 ≤ k → IsRegularLocalRing (Localization.AtPrime 𝔭)`, with `Ideal.height` and \
  `IsRegularLocalRing`, as in tag 031S; the source's `dim(R_𝔭) ≤ k` is `Ideal.height 𝔭 ≤ k` by \
  `IsLocalization.AtPrime.ringKrullDim_eq_height`. The bound `k` is generalized from a \
  non-negative integer to an element of `ℕ∞`, whose top value recovers tag 07NG. The ring map \
  `R → S` is an `Algebra R S` instance and its faithful flatness is `Module.FaithfullyFlat R S`.", ega "IV 6.5.3" "(i), affine case"]
public theorem _root_.isNoetherianRing_and_isRegularLocalRing_atPrime_of_faithfullyFlat
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [IsNoetherianRing S] {k : ℕ∞}
    (hS : ∀ (q : Ideal S) [q.IsPrime], q.height ≤ k →
      IsRegularLocalRing (Localization.AtPrime q)) :
    IsNoetherianRing R ∧
      ∀ (p : Ideal R) [p.IsPrime], p.height ≤ k →
        IsRegularLocalRing (Localization.AtPrime p) := by
  have := isNoetherianRing_of_faithfullyFlat R S
  refine ⟨this, fun p _ hpk => ?_⟩
  obtain ⟨q, _, _, hq⟩ := Ideal.exists_isPrime_liesOver_height_eq_of_faithfullyFlat S p
  have := hS q (hq.trans_le hpk)
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  exact IsRegularLocalRing.of_flat_of_isLocalHom (Localization.AtPrime q)

end DCAG.Serre.RegularityDescent

end

@[expose] public section

end
