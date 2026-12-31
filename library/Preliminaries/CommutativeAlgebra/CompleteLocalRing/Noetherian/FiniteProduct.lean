/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteLocalRing/Noetherian/FiniteProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Idempotents
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite algebras over complete Noetherian local rings

## Main definitions

* `IsNoetherianCompleteLocalRing`: a ring is Noetherian, local and complete.

## Main results

* `exists_ringEquiv_pi_isNoetherianCompleteLocalRing`: a finite algebra over such a ring is a finite
  product of such rings.

## References

* [Stacks Project, Tag 0325](https://stacks.math.columbia.edu/tag/0325)
-/

@[expose] public section

universe u v

open Polynomial

/-- A *Noetherian complete local ring* is a commutative ring `R` that is Noetherian, local (with a
unique maximal ideal, nontrivial), and complete with respect to the maximal-ideal-adic topology. -/
@[ega "0 7.1.2" "special case",
  ega "0 7.1.9" "special case",
  ega "III 5.1.1" "special case",
  sga "2 X 2.1",
  sga "3 XX 1.10",
  sga "7 VI 1.15" "partial",
  sga "7 VI 5.11" "partial"]
structure IsNoetherianCompleteLocalRing (R : Type*) [CommRing R] : Prop where
  /-- `R` is Noetherian. -/
  isNoetherian : IsNoetherianRing R
  /-- `R` is local (unique maximal ideal, nontrivial). -/
  isLocal : IsLocalRing R
  /-- `R` is complete with respect to the maximal-ideal-adic topology. -/
  isComplete : @IsAdicComplete R _ (@IsLocalRing.maximalIdeal R _ isLocal) R _ _

/-- The closed fibre `S ⧸ m·S` of a finite algebra `S` over a local ring `R` is Artinian. -/
lemma isArtinianRing_quotient_map_maximalIdeal {R S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S] :
    IsArtinianRing (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) := by
  let : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  let : Algebra (R ⧸ IsLocalRing.maximalIdeal R)
      (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have : Module.Finite (R ⧸ IsLocalRing.maximalIdeal R)
      (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  exact IsArtinianRing.of_finite (R ⧸ IsLocalRing.maximalIdeal R) _

/-- The image of the Jacobson radical lies in the Jacobson radical. -/
private lemma _root_.Ideal.map_jacobson_bot_le {S : Type*} [CommRing S] (J : Ideal S) :
    (⊥ : Ideal S).jacobson.map (Ideal.Quotient.mk J) ≤ (⊥ : Ideal (S ⧸ J)).jacobson := by
  refine Ideal.map_le_iff_le_comap.2 fun x hx ↦ Ideal.mem_jacobson_bot.2 fun y ↦ ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  simpa using (Ideal.mem_jacobson_bot.1 hx y).map (Ideal.Quotient.mk J)

/-- A finite algebra over a local ring has finitely many maximal ideals. -/
private lemma finite_maximalSpectrum_of_finite (R : Type*) {S : Type*} [CommRing R] [IsLocalRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S] : Finite (MaximalSpectrum S) := by
  set J := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  have : IsArtinianRing (S ⧸ J) := isArtinianRing_quotient_map_maximalIdeal
  have hJ (m : MaximalSpectrum S) : J ≤ m.asIdeal := Ideal.map_le_iff_le_comap.2
    (IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) m.asIdeal)).ge
  have hc (m : MaximalSpectrum S) : (m.asIdeal.map (Ideal.Quotient.mk J)).comap
      (Ideal.Quotient.mk J) = m.asIdeal := by
    rw [Ideal.comap_map_mk (hJ m)]
  refine .of_injective (β := MaximalSpectrum (S ⧸ J)) (fun m ↦ ⟨m.asIdeal.map (Ideal.Quotient.mk J),
    .map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by simpa using hJ m)⟩)
    fun m n h ↦ MaximalSpectrum.ext ?_
  rw [← hc m, ← hc n]
  exact congrArg (fun I ↦ I.asIdeal.comap (Ideal.Quotient.mk J)) h

/-- A finite algebra over a complete Noetherian local ring is complete for its Jacobson radical. -/
private lemma isAdicComplete_jacobson_of_finite {R : Type u} [CommRing R]
    (hR : IsNoetherianCompleteLocalRing R) {S : Type v} [CommRing S] [Algebra R S]
    [Module.Finite R S] : IsAdicComplete (⊥ : Ideal S).jacobson S := by
  have := hR.isLocal
  have := hR.isNoetherian
  have := hR.isComplete
  have hJ : IsAdicComplete ((IsLocalRing.maximalIdeal R).map (algebraMap R S)) S :=
    (IsAdicComplete.map_algebraMap_iff _ S).2
      (isAdicComplete_of_iInf_smul_eq_bot _
        (Ideal.iInf_pow_smul_eq_bot_of_le_jacobson _ (IsLocalRing.maximalIdeal_le_jacobson ⊥)))
  set J := (IsLocalRing.maximalIdeal R).map (algebraMap R S)
  have hle : J ≤ (⊥ : Ideal S).jacobson := IsAdicComplete.le_jacobson_bot J
  have : IsArtinianRing (S ⧸ J) := isArtinianRing_quotient_map_maximalIdeal
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := S ⧸ J)
  have hpow : (⊥ : Ideal S).jacobson ^ (n + 1) ≤ J := by
    refine (Ideal.pow_le_pow_right n.le_succ).trans ?_
    rw [← Ideal.mk_ker (I := J), ← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow, eq_bot_iff]
    exact (Ideal.pow_right_mono (Ideal.map_jacobson_bot_le _) n).trans hn.le
  exact (isAdicComplete_iff_of_pow_le _ _ one_pos n.succ_pos
    ((pow_one J).le.trans hle) hpow S).1 hJ

/-- An idempotent modulo `I` of a ring that is henselian along `I` lifts. -/
private lemma exists_isIdempotentElem_sub_mem {S : Type*} [CommRing S] {I : Ideal S}
    [HenselianRing S I] {a : S} (ha : a * a - a ∈ I) : ∃ e, IsIdempotentElem e ∧ e - a ∈ I := by
  obtain ⟨e, he, hea⟩ := HenselianRing.is_henselian (I := I) (X ^ 2 - X : S[X])
    (by monicity!) a (by simpa [sq] using ha) (.of_mul_eq_one
      (Ideal.Quotient.mk I (2 * a - 1)) <| by
        rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
        convert I.mul_mem_left 4 ha using 1
        simp; ring)
  exact ⟨e, sub_eq_zero.1 (by simpa [sq] using he), hea⟩

private lemma IsIdempotentElem.eq_zero_of_forall_mem {A : Type*} [CommRing A] {x : A}
    (hx : IsIdempotentElem x) (h : ∀ m : MaximalSpectrum A, x ∈ m.asIdeal) : x = 0 := by
  have hu := Ideal.mem_jacobson_bot.1 (Ideal.mem_sInf.2 fun {m} hm ↦ h ⟨m, hm.2⟩) (-1)
  refine hu.mul_left_eq_zero.1 ?_
  linear_combination -hx.eq

/-- Let `A` have finitely many maximal ideals `m`, and for each of them an idempotent `g m ∉ m` that
lies in all the others. The `g m` form a complete orthogonal family. -/
private lemma completeOrthogonalIdempotents_of_forall_mem {A : Type*} [CommRing A]
    [Fintype (MaximalSpectrum A)] {g : MaximalSpectrum A → A} (hg : ∀ m, IsIdempotentElem (g m))
    (hgn : ∀ m, g m ∉ m.asIdeal) (hgm : ∀ m n, n ≠ m → g m ∈ n.asIdeal) :
    CompleteOrthogonalIdempotents g := by
  classical
  have ho : OrthogonalIdempotents g := ⟨hg, fun i j hij ↦
    ((hg i).mul (hg j)).eq_zero_of_forall_mem fun m ↦ by
      obtain rfl | hm := eq_or_ne m i
      · exact Ideal.mul_mem_left _ _ (hgm _ _ hij)
      · exact Ideal.mul_mem_right _ _ (hgm _ _ hm)⟩
  refine ⟨ho, (sub_eq_zero.mp
    (ho.isIdempotentElem_sum.one_sub.eq_zero_of_forall_mem fun m ↦ ?_)).symm⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ← sub_sub]
  refine sub_mem ?_ (sum_mem fun n hn ↦ hgm _ _ (Finset.ne_of_mem_erase hn).symm)
  exact (m.isMaximal.isPrime.mem_or_mem
    ((hg m).mul_one_sub_self.symm ▸ zero_mem m.asIdeal)).resolve_left (hgn m)

/-- Let `S` have finitely many maximal ideals and be complete for its Jacobson radical. For every
maximal ideal `m` there is an idempotent that is `1` modulo `m` and `0` modulo the others. -/
private lemma exists_isIdempotentElem_one_sub_mem {S : Type*} [CommRing S]
    [Finite (MaximalSpectrum S)] [IsAdicComplete (⊥ : Ideal S).jacobson S] (m : MaximalSpectrum S) :
    ∃ g : S, IsIdempotentElem g ∧ 1 - g ∈ m.asIdeal ∧ ∀ n ≠ m, g ∈ n.asIdeal := by
  classical
  have := Fintype.ofFinite (MaximalSpectrum S)
  have hle (m : MaximalSpectrum S) : (⊥ : Ideal S).jacobson ≤ m.asIdeal :=
    sInf_le ⟨bot_le, m.isMaximal⟩
  obtain ⟨a, ha⟩ := Ideal.exists_forall_sub_mem_ideal (I := MaximalSpectrum.asIdeal (R := S))
    (fun m n h ↦ Ideal.isCoprime_of_isMaximal fun h' ↦ h (MaximalSpectrum.ext h'))
    (Pi.single m 1)
  have ham : a - 1 ∈ m.asIdeal := by simpa using ha m
  have han (n) (hn : n ≠ m) : a ∈ n.asIdeal := by simpa [hn] using ha n
  obtain ⟨g, hg, hga⟩ := exists_isIdempotentElem_sub_mem (I := (⊥ : Ideal S).jacobson) (a := a) <|
    Ideal.mem_sInf.2 fun {n} hn ↦ by
      rcases eq_or_ne (⟨n, hn.2⟩ : MaximalSpectrum S) m with rfl | h
      · simpa [mul_sub] using n.mul_mem_left a ham
      · exact n.sub_mem (n.mul_mem_left _ (han _ h)) (han _ h)
  refine ⟨g, hg, ?_, fun n hn ↦ ?_⟩
  · simpa using neg_mem (add_mem (hle m hga) ham)
  · simpa using add_mem (hle n hga) (han n hn)

/-- If `g ∈ S` is `1` modulo the maximal ideal `m` and `0` modulo the others, then `S / (1 - g)` is
local. -/
private lemma isLocalRing_quotient_span_one_sub {S : Type*} [CommRing S] {g : S}
    (m : MaximalSpectrum S) (hgm : 1 - g ∈ m.asIdeal) (hgn : ∀ n ≠ m, g ∈ n.asIdeal) :
    IsLocalRing (S ⧸ Ideal.span {1 - g}) := by
  have : Nontrivial (S ⧸ Ideal.span {1 - g}) := Ideal.Quotient.nontrivial_iff.2 <|
    ne_top_of_le_ne_top m.isMaximal.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hgm)
  have hM (M : Ideal (S ⧸ Ideal.span {1 - g})) (hM : M.IsMaximal) :
      M.comap (Ideal.Quotient.mk _) = m.asIdeal := by
    have hmax := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective (K := M)
    by_contra h
    refine hmax.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have h1 : 1 - g ∈ M.comap (Ideal.Quotient.mk (Ideal.span {1 - g})) := by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
      exact M.zero_mem
    simpa using add_mem h1 (hgn ⟨_, hmax⟩ fun h' ↦ h (congrArg MaximalSpectrum.asIdeal h'))
  obtain ⟨M, hM'⟩ := Ideal.exists_maximal (S ⧸ Ideal.span {1 - g})
  exact .of_unique_max_ideal ⟨M, hM', fun N hN ↦ Ideal.comap_injective_of_surjective _
    Ideal.Quotient.mk_surjective ((hM N hN).trans (hM M hM').symm)⟩

/-- A ring with finitely many maximal ideals that is complete for its Jacobson radical has a
complete orthogonal family of idempotents `e i` with `S/(1 - e i)` local. -/
private lemma exists_completeOrthogonalIdempotents_isLocalRing {S : Type*} [CommRing S]
    [Finite (MaximalSpectrum S)] [IsAdicComplete (⊥ : Ideal S).jacobson S] :
    ∃ (k : ℕ) (e : Fin k → S), CompleteOrthogonalIdempotents e ∧
      ∀ i, IsLocalRing (S ⧸ Ideal.span {1 - e i}) := by
  have := Fintype.ofFinite (MaximalSpectrum S)
  choose g hg hgm hgn using exists_isIdempotentElem_one_sub_mem (S := S)
  have hgm' (m) : g m ∉ m.asIdeal := fun h ↦
    m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem (hgm m) h))
  let σ := (Fintype.equivFin (MaximalSpectrum S)).symm
  exact ⟨_, g ∘ σ, (CompleteOrthogonalIdempotents.equiv σ).2
    (completeOrthogonalIdempotents_of_forall_mem hg hgm' fun m n h ↦ hgn m n h),
    fun i ↦ isLocalRing_quotient_span_one_sub (σ i) (hgm _) (hgn _)⟩

/-- A finite algebra over a complete Noetherian local ring is a finite product of complete
Noetherian local rings. -/
@[stacks 0325,
  ega "0 22.3.1" "special case",
  ega "IV 18.5.9" "(ii), special case",
  ega "IV 5.4.3" "special case",
  sga "1 III 1.4" "special case",
  sga "3 VIIB 0.1.1" "special case",
  sga "3 XV 1.5" "partial",
  sga "3 XV 3.9",
  sga "4 VIII 4.1" "(i), special case"]
theorem exists_ringEquiv_pi_isNoetherianCompleteLocalRing
    {R : Type u} [CommRing R] (hR : IsNoetherianCompleteLocalRing R)
    {S : Type v} [CommRing S] [Algebra R S] [Module.Finite R S] :
    ∃ (m : ℕ) (T : Fin m → Type v) (_ : ∀ i, CommRing (T i)),
      (∀ i, IsNoetherianCompleteLocalRing (T i)) ∧
      Nonempty (S ≃+* (Π i, T i)) := by
  have := hR.isLocal
  have := hR.isNoetherian
  have := isAdicComplete_jacobson_of_finite hR (S := S)
  have := finite_maximalSpectrum_of_finite R (S := S)
  obtain ⟨k, e, he, hloc⟩ := exists_completeOrthogonalIdempotents_isLocalRing (S := S)
  refine ⟨k, fun i ↦ S ⧸ Ideal.span {1 - e i}, inferInstance, fun i ↦ ?_,
    ⟨RingEquiv.ofBijective _ he.bijective_pi⟩⟩
  have := hloc i
  have := IsNoetherianRing.of_finite R S
  have := isAdicComplete_jacobson_of_finite hR (S := S ⧸ Ideal.span {1 - e i})
  rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at this
  exact ⟨inferInstance, inferInstance, this⟩
