/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/SequenceSpreadingOut.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.MoreOnAlgebra.RegularImmersion.Sequence
import Preliminaries.CommutativeAlgebra.Module.IdealSmulTop
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Regular sequences on a fibre in a neighbourhood

Let `A ⟶ B` be flat and of finite presentation, `q` a prime of `B` over `p`, and `f₁, …, f_r ∈ q` a
regular sequence in `B_q / p B_q`.

## Main results

* `DCAG.RingTheory.SpreadingOut.isRegular_atPrime_and_flat_quotients_of_isRegular_fibre`: the
  sequence is regular in `B_q`, and the quotients `B_q / (f₁, …, f_k)` are flat over `A`.
* `DCAG.RingTheory.SpreadingOut.exists_notMem_isWeaklyRegular_and_flat_quotient_away`: for some `g
  ∉ q` the sequence is weakly regular in `B_g` and the quotient is flat over `A`.

## References

* [Stacks Project, Tag 062Y](https://stacks.math.columbia.edu/tag/062Y)
* [Stacks Project, Tag 0470](https://stacks.math.columbia.edu/tag/0470)
* [Stacks Project, Tag 00RC](https://stacks.math.columbia.edu/tag/00RC)
* [Stacks Project, Lemma 31.22.8 (Tag 063W)](https://stacks.math.columbia.edu/tag/063W)
-/

@[expose] public section

namespace DCAG.RingTheory.SpreadingOut

open RingTheory.Sequence

section Elementary

variable {B : Type*} [CommRing B]

/-- The images of `f₁, …, f_r` form a weakly regular sequence in `B_g` exactly when, for every `k`
and every `x ∈ B`, a power of `g` carrying `f_k x` into `(f₁, …, f_{k-1})` forces a power of `g`
carrying `x` there. -/
private lemma isWeaklyRegular_away_iff {r : ℕ} (f : Fin r → B) (g : B) :
    IsWeaklyRegular (Localization.Away g)
        (List.ofFn fun i ↦ algebraMap B (Localization.Away g) (f i)) ↔
      ∀ k : Fin r, ∀ x : B, (∃ u ∈ Submonoid.powers g, u * (f k * x) ∈ partialIdeal f k.val) →
        ∃ u ∈ Submonoid.powers g, u * x ∈ partialIdeal f k.val := by
  have key (k : Fin r) :
      IsSMulRegular (Localization.Away g ⧸ Ideal.ofList
          ((List.ofFn fun j ↦ algebraMap B (Localization.Away g) (f j)).take k.val) •
            (⊤ : Submodule (Localization.Away g) (Localization.Away g)))
        (algebraMap B (Localization.Away g) (f k)) ↔
      ∀ x : B, (∃ u ∈ Submonoid.powers g, u * (f k * x) ∈ partialIdeal f k.val) →
        ∃ u ∈ Submonoid.powers g, u * x ∈ partialIdeal f k.val := by
    rw [Ideal.smul_top_eq_self, ← map_partialIdeal]
    exact isSMulRegular_quotientMap_iff (partialIdeal f k.val) (Submonoid.powers g)
      (Localization.Away g) (f k)
  constructor
  · intro h k
    exact (key k).mp (by simpa using h.regular_mod_prev k.val (by simp))
  · intro h
    refine (isWeaklyRegular_iff_Fin _ _).mpr fun i ↦ ?_
    have hilt : i.val < r := by simpa using i.isLt
    simpa using (key ⟨i.val, hilt⟩).mpr (h ⟨i.val, hilt⟩)

/-- Weak regularity of a sequence in `B_g` passes to the further localization `B_{gc}`. -/
private lemma isWeaklyRegular_away_of_mul_right {r : ℕ} (f : Fin r → B) (g c : B)
    (h : IsWeaklyRegular (Localization.Away g)
      (List.ofFn fun i ↦ algebraMap B (Localization.Away g) (f i))) :
    IsWeaklyRegular (Localization.Away (g * c))
      (List.ofFn fun i ↦ algebraMap B (Localization.Away (g * c)) (f i)) := by
  rw [isWeaklyRegular_away_iff] at h ⊢
  intro k x hx
  obtain ⟨-, ⟨m, rfl⟩, hmem⟩ := hx
  obtain ⟨-, ⟨n, rfl⟩, hmem'⟩ := h k (c ^ m * x) ⟨g ^ m, ⟨m, rfl⟩, by
    rw [show g ^ m * (f k * (c ^ m * x)) = (g * c) ^ m * (f k * x) by rw [mul_pow]; ring]
    exact hmem⟩
  refine ⟨(g * c) ^ max n m, ⟨max n m, rfl⟩, ?_⟩
  rw [show (g * c) ^ max n m * x
      = g ^ (max n m - n) * c ^ (max n m - m) * (g ^ n * (c ^ m * x)) by
    rw [mul_pow, show g ^ max n m = g ^ (max n m - n) * g ^ n by rw [← pow_add]; congr 1; lia,
      show c ^ max n m = c ^ (max n m - m) * c ^ m by rw [← pow_add]; congr 1; lia]
    ring]
  exact Ideal.mul_mem_left _ _ hmem'

end Elementary

section Spreading

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- Let `A → B` be flat and of finite presentation and `q` a prime of `B` over `p = A ∩ q`. If the
images of `f₁, …, f_r` in `B_q/pB_q` form a regular sequence, then so do those in `B_q`, and every
`B_q/(f₁, …, f_k)` is flat over `A`. -/
theorem isRegular_atPrime_and_flat_quotients_of_isRegular_fibre
    [Module.Flat A B] [Algebra.FinitePresentation A B]
    (q : Ideal B) [q.IsPrime] {r : ℕ} (f : Fin r → B)
    (hfib : IsRegular
      (Localization.AtPrime q ⧸
        (q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime q)))
      (List.ofFn fun i ↦ algebraMap B (Localization.AtPrime q) (f i))) :
    IsRegular (Localization.AtPrime q)
        (List.ofFn fun i ↦ algebraMap B (Localization.AtPrime q) (f i)) ∧
      ∀ k : ℕ, Module.Flat A (Localization.AtPrime q ⧸
        Ideal.ofList
          ((List.ofFn fun j ↦ algebraMap B (Localization.AtPrime q) (f j)).take k)) := by
  classical
  let T := Localization.AtPrime q
  let p := q.comap (algebraMap A B)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have : q.LiesOver p := ⟨rfl⟩
  let P := Localization.AtPrime p
  let : Algebra P T := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap P T) :=
    Localization.isLocalHom_localRingHom p q (algebraMap A B) rfl
  have : Module.Flat P T :=
    (Module.flat_iff_of_isLocalization P p.primeCompl T).mpr inferInstance
  have hess : (algebraMap P T).EssentiallyOfFinitePresentation :=
    Koszul.essentiallyOfFinitePresentation_localization (S := B) p.primeCompl q.primeCompl
      (by rintro _ ⟨x, hx, rfl⟩; exact hx)
  have hmax : (IsLocalRing.maximalIdeal P).map (algebraMap P T) = p.map (algebraMap A T) :=
    map_maximalIdeal_eq_map_of_isLocalization p
  have hfib' : IsRegular
      (T ⧸ ((IsLocalRing.maximalIdeal P).map (algebraMap P T) • (⊤ : Submodule T T)))
      (List.ofFn fun i ↦ algebraMap B T (f i)) := by
    rwa [Ideal.smul_top_eq_self, hmax]
  obtain ⟨h1, h2⟩ := Module.Flat.isRegular_and_flat_quotient_ofList_smul_of_isRegular_maximalIdeal
    (R := P) (S := T) (M := T) hess _ hfib'
  refine ⟨h1, fun k ↦ ?_⟩
  have h3 := h2 k
  rw [Ideal.smul_top_eq_self] at h3
  exact Module.Flat.trans A P _

/-- Let `A → B` be flat and of finite presentation, `q` a prime of `B` over `p = A ∩ q` and `f₁, …,
f_r ∈ q`. If the images of `f₁, …, f_r` in `B_q/pB_q` form a regular sequence, then for some `g ∉ q`
the sequence is weakly regular in `B_g` and `B_g/(f₁, …, f_r)B_g` is flat over `A` ([Stacks, Tag
062Y, (3)]). -/
@[ega "IV 11.3.8" "(c), special case"]
theorem exists_notMem_isWeaklyRegular_and_flat_quotient_away
    [Module.Flat A B] [Algebra.FinitePresentation A B]
    (q : Ideal B) [q.IsPrime] {r : ℕ} (f : Fin r → B) (hq : ∀ i, f i ∈ q)
    (hfib : IsRegular
      (Localization.AtPrime q ⧸
        (q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime q)))
      (List.ofFn fun i ↦ algebraMap B (Localization.AtPrime q) (f i))) :
    ∃ g ∉ q,
      IsWeaklyRegular (Localization.Away g)
          (List.ofFn fun i ↦ algebraMap B (Localization.Away g) (f i)) ∧
        Module.Flat A (Localization.Away g ⧸
          (Ideal.span (Set.range f)).map (algebraMap B (Localization.Away g))) := by
  classical
  obtain ⟨hregT, hflatT⟩ := isRegular_atPrime_and_flat_quotients_of_isRegular_fibre q f hfib
  obtain ⟨g₁, hg₁, hwr⟩ :=
    exists_notMem_isWeaklyRegular_away_of_isRegular_atPrime q f hq hregT hflatT
  obtain ⟨g₂, hg₂, hg₂forall⟩ := exists_notMem_forall_flat_atPrime_quotient_of_fg q
    (Ideal.span (Set.range f)) (Submodule.fg_span (Set.finite_range f))
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr hq))
    (by rw [← partialIdeal_length f, map_partialIdeal]; exact hflatT r)
  refine ⟨g₁ * g₂, fun hmem ↦ (‹q.IsPrime›.mem_or_mem hmem).elim hg₁ hg₂,
    isWeaklyRegular_away_of_mul_right f g₁ g₂ hwr, ?_⟩
  refine flat_quotient_away_of_forall_of_fg (Ideal.span (Set.range f)) (g₁ * g₂) fun Q' hQ' ↦ ?_
  refine hg₂forall Q' fun hmem ↦ hQ' ?_
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ hmem

end Spreading

end DCAG.RingTheory.SpreadingOut

end
