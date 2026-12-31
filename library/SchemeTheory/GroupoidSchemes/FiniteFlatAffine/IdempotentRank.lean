/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FiniteFlatAffine/IdempotentRank.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.Basic.Localization

/-!
# Idempotent decomposition of a finite projective module by its rank

The rank of a finite projective module is locally constant, so finitely many orthogonal idempotents
decompose the base ring into pieces on which it is constant. On such a piece the norm of a scalar
is its power by the rank.

## Main results

* `Module.exists_idempotent_rankAtStalk_decomposition`: the decomposition.
* `Module.rankAtStalk_pos_of_algHom`: an algebra with a retraction onto its base has positive rank.
* `ProjectiveDeterminant.idempotent_mul_det_lmul_algebraMap`: the norm of a scalar on a piece of
  constant rank.
* `RingHom.exists_pow_eq_map_of_idempotents`: powers descending on each piece have a common power
  which descends.
-/

@[expose] public section

universe u

/-- Two idempotents whose basic opens are disjoint are orthogonal. -/
private theorem IsIdempotentElem.mul_eq_zero_of_basicOpen {R : Type u} [CommRing R] {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (h : ∀ p : PrimeSpectrum R, e ∉ p.asIdeal → f ∈ p.asIdeal) : e * f = 0 := by
  refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem (he.mul hf) IsIdempotentElem.zero ?_
  rw [PrimeSpectrum.basicOpen_zero, PrimeSpectrum.basicOpen_mul]
  exact eq_bot_iff.2 fun p hp ↦ hp.2 (h p hp.1)

/-- Orthogonal idempotents whose basic opens cover the spectrum have sum `1`. -/
private theorem sum_eq_one_of_basicOpen {R : Type u} [CommRing R] {ι : Type*} [Fintype ι]
    {e : ι → R} (he : ∀ i, IsIdempotentElem (e i)) (horth : ∀ i j, i ≠ j → e i * e j = 0)
    (hcov : ∀ p : PrimeSpectrum R, ∃ i, e i ∉ p.asIdeal) : ∑ i, e i = 1 := by
  classical
  have hmul (i : ι) : e i * ∑ j, e j = e i := by
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj ↦ horth i j hj.symm) (by simp), he i]
  refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem ?_ IsIdempotentElem.one ?_
  · change (∑ i, e i) * ∑ j, e j = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ hmul i
  · rw [PrimeSpectrum.basicOpen_one]
    refine eq_top_iff.2 fun p _ hp ↦ ?_
    obtain ⟨i, hi⟩ := hcov p
    exact hi (hmul i ▸ p.asIdeal.mul_mem_left _ hp)

namespace Module

/-- A finite projective module splits into finitely many idempotent pieces on which its rank is
constant. -/
theorem exists_idempotent_rankAtStalk_decomposition {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ∃ (ι : Type) (_ : Fintype ι) (rank : ι → ℕ) (e : ι → R),
      ∑ i, e i = 1 ∧ (∀ i, IsIdempotentElem (e i)) ∧
      (∀ (i : ι) (p : PrimeSpectrum R), e i ∉ p.asIdeal ↔ rankAtStalk M p = rank i) ∧
      ∀ i : ι, rank i ∈ Set.range (rankAtStalk (R := R) M) := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  have hfin : (Set.range (rankAtStalk (R := R) M)).Finite := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image isLocallyConstant_rankAtStalk.continuous).finite
      (isDiscrete_iff_discreteTopology.2 inferInstance)
  have : Finite (Set.range (rankAtStalk (R := R) M)) := hfin.to_subtype
  let e (n : Set.range (rankAtStalk (R := R) M)) : R :=
    ProjectiveDeterminant.rankIdempotent (M := M) n
  have hid n : IsIdempotentElem (e n) := (ProjectiveDeterminant.rankIdempotent_spec n.1).1
  have hmem n (p : PrimeSpectrum R) : e n ∉ p.asIdeal ↔ rankAtStalk M p = n :=
    (Set.ext_iff.1 (ProjectiveDeterminant.rankIdempotent_spec (M := M) n.1).2 p).symm
  refine ⟨_, Fintype.ofFinite _, Subtype.val, e, ?_, hid, hmem, Subtype.property⟩
  let := Fintype.ofFinite (Set.range (rankAtStalk (R := R) M))
  refine sum_eq_one_of_basicOpen hid (fun i j hij ↦ ?_) fun p ↦ ⟨⟨_, p, rfl⟩, (hmem _ p).2 rfl⟩
  exact (hid i).mul_eq_zero_of_basicOpen (hid j) fun p hi ↦ not_not.1 fun hj ↦
    hij (Subtype.ext (((hmem i p).1 hi).symm.trans ((hmem j p).1 hj)))

/-- A finite flat algebra with a retraction onto its base ring has positive rank. -/
theorem rankAtStalk_pos_of_algHom {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Module.Flat R B] (ε : B →ₐ[R] R) (p : PrimeSpectrum R) :
    0 < rankAtStalk B p := by
  refine (rankAtStalk_pos_iff_mem_support (M := B) p).2 (mem_support_iff'.2 ⟨1, fun r hr h ↦ hr ?_⟩)
  have : r = 0 := by simpa using congrArg ε h
  exact this ▸ p.asIdeal.zero_mem

end Module

namespace ProjectiveDeterminant

/-- On an idempotent piece of the base ring where a finite projective algebra has constant rank `r`,
the norm of a scalar is its `r`-th power. -/
theorem idempotent_mul_det_lmul_algebraMap {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Module.Projective R B] {e : R} (he : IsIdempotentElem e) (r : ℕ)
    (hr : ∀ p : PrimeSpectrum R, e ∉ p.asIdeal → Module.rankAtStalk B p = r) (x : R) :
    e * det (Algebra.lmul R B (algebraMap R B x)) = e * x ^ r := by
  have hmul : Algebra.lmul R B (algebraMap R B x) = x • (LinearMap.id : B →ₗ[R] B) := by
    ext b; simp [Algebra.smul_def]
  refine Module.eq_of_localization_maximal
    (Mₚ := fun (P : Ideal R) [P.IsMaximal] ↦ Localization.AtPrime P)
    (f := fun P _ ↦ Algebra.linearMap R (Localization.AtPrime P)) _ _ fun P hP ↦ ?_
  let Q := LocalizedModule P.primeCompl B
  have : Module.Free (Localization.AtPrime P) Q := Module.free_of_flat_of_isLocalRing
  have heP := he.map (algebraMap R (Localization.AtPrime P))
  simp only [Algebra.linearMap_apply, map_mul]
  by_cases hPmem : e ∈ P
  · have hunit : IsUnit (1 - algebraMap R (Localization.AtPrime P) e) :=
      IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ P e).2 hPmem)
    rw [sub_eq_self.1 ((IsIdempotentElem.iff_eq_one_of_isUnit hunit).1 heP.one_sub), zero_mul,
      zero_mul]
  · have hmap : LocalizedModule.map P.primeCompl (x • (LinearMap.id : B →ₗ[R] B)) =
        algebraMap R (Localization.AtPrime P) x • LinearMap.id := by
      refine LinearMap.ext fun y ↦ ?_
      induction y with
      | _ b s => simp [map_smul]
    rw [hmul, det_localization, hmap, det_eq_linearMap_det_of_basis (Module.finBasis _ Q),
      LinearMap.det_smul, LinearMap.det_id, mul_one, map_pow]
    exact congrArg (fun n ↦ _ * _ ^ n) (hr ⟨P, inferInstance⟩ hPmem)

end ProjectiveDeterminant

namespace RingHom

/-- Powers which descend on finitely many idempotent pieces have a common positive power which
descends globally. -/
theorem exists_pow_eq_map_of_idempotents {R T : Type u} {ι : Type*} [CommRing R]
    [CommRing T] [Fintype ι] (φ : R →+* T) (x : T) (rank : ι → ℕ) (e : ι → R) (p : R)
    (hsum : ∑ i, e i = 1) (hid : ∀ i, IsIdempotentElem (e i)) (hrank : ∀ i, 0 < rank i)
    (hlocal : ∀ i, φ (e i) * φ p = φ (e i) * x ^ rank i) :
    ∃ (n : ℕ) (_ : 0 < n) (q : R), φ q = x ^ n := by
  set n := ∏ i, rank i with hn
  refine ⟨n, Finset.prod_pos fun i _ ↦ hrank i, ∑ i, e i * (e i * p) ^ (n / rank i), ?_⟩
  rw [map_sum]
  simp only [map_mul, map_pow]
  have hmul (i : ι) : rank i * (n / rank i) = n :=
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem (fun j ↦ rank j) (Finset.mem_univ i))
  simp_rw [hlocal, mul_pow, ← pow_mul, hmul]
  have hterm (i : ι) : φ (e i) * (φ (e i) ^ (n / rank i) * x ^ n) = φ (e i) * x ^ n := by
    rw [← mul_assoc, ← pow_succ', ← map_pow, (hid i).pow_succ_eq]
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← map_sum, hsum, map_one, one_mul]

end RingHom

end
