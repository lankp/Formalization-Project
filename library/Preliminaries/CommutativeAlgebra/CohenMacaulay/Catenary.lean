/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/Catenary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.MvPolynomial
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support

/-!
# Cohen–Macaulay modules of full support and catenary rings

## Main results

* `Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ`: a Noetherian ring with a
  finite Cohen–Macaulay module of full support is universally catenary.

## References

* [Stacks Project, Tag 00NM](https://stacks.math.columbia.edu/tag/00NM)
* [Stacks Project, Tag 0AAE](https://stacks.math.columbia.edu/tag/0AAE)
-/

@[expose] public section

universe u v

namespace DCAG.CohenMacaulay.UniversallyCatenary

/-- A maximal chain of primes: a series for the covering relation on the prime spectrum, the shape
Lemma 0AAE takes its chains in. -/
private abbrev CovSeries (R : Type*) [CommRing R] :=
  RelSeries {(p, q) : PrimeSpectrum R × PrimeSpectrum R | p ⋖ q}

/-- Every term of a series for the covering relation is at most its last term. -/
private theorem covSeries_le_last {α : Type*} [Preorder α]
    (s : RelSeries {(a, b) : α × α | a ⋖ b}) (i : Fin (s.length + 1)) : s i ≤ s.last :=
  LTSeries.monotone ⟨s.length, s.toFun, fun i ↦ CovBy.lt (s.step i)⟩ (Fin.le_last i)

/-- Two elements whose heights are `n` and `n + 1` and which are comparable form a covering pair:
an element strictly between them would have height strictly between `n` and `n + 1`. -/
private theorem covBy_of_height_eq_of_height_eq {α : Type*} [Preorder α] {a b : α} {n : ℕ}
    (hab : a < b) (ha : Order.height a = n) (hb : Order.height b = (n : ℕ∞) + 1) : a ⋖ b := by
  refine ⟨hab, fun c hac hcb ↦ ?_⟩
  have h1 : (n : ℕ∞) + 1 ≤ Order.height c := ha ▸ Order.height_add_one_le hac
  have h2 : Order.height c + 1 ≤ (n : ℕ∞) + 1 := hb ▸ Order.height_add_one_le hcb
  have h3 : ((n : ℕ∞) + 1) + 1 ≤ (n : ℕ∞) + 1 := le_trans (by gcongr) h2
  simp [ENat.add_one_le_iff] at h3

/-- In a ring whose primes have finite height, every prime is the end of a maximal chain of primes
that starts at a minimal prime. -/
private theorem exists_covSeries_isMin_head {R : Type*} [CommRing R] [IsNoetherianRing R]
    (q : PrimeSpectrum R) : ∃ s : CovSeries R, IsMin s.head ∧ s.last = q := by
  obtain ⟨l, hlast, hlen⟩ := Ideal.exists_ltSeries_length_eq_height q.asIdeal
  have hidx : ∀ i : Fin (l.length + 1), Order.height (l i) = ((i : ℕ) : ℕ∞) := fun i ↦
    Order.height_eq_index_of_length_eq_height_last
      (by rw [hlast, ← PrimeSpectrum.height_eq_orderHeight, hlen]) i
  refine ⟨⟨l.length, l.toFun, fun i ↦ covBy_of_height_eq_of_height_eq (n := (i : ℕ)) (l.step i)
    (by simpa using hidx i.castSucc) (by simpa using hidx i.succ)⟩, ?_, hlast⟩
  exact (Order.height_eq_zero (x := l.toFun 0)).mp (by simpa using hidx 0)

/-- In a Noetherian ring a chain of primes ending at `𝔮` has length at most `height 𝔮`. -/
private theorem length_le_toNat_height {R : Type*} [CommRing R] [IsNoetherianRing R]
    {q : PrimeSpectrum R} (t : LTSeries (PrimeSpectrum R)) (htl : t.last = q) :
    t.length ≤ q.asIdeal.height.toNat := by
  have h1 : (t.length : ℕ∞) ≤ q.asIdeal.height := by
    rw [PrimeSpectrum.height_eq_orderHeight]; exact htl ▸ Order.length_le_height_last
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := q.asIdeal))
  rw [← hn] at h1 ⊢
  simpa using h1

/-- If `Supp(M) = Spec(R)`, then `Supp(M_𝔮) = Spec(R_𝔮)`. -/
private theorem support_localizedModule_atPrime_eq_univ {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] (q : Ideal R) [q.IsPrime]
    (h : Module.support R M = Set.univ) :
    Module.support (Localization.AtPrime q) (LocalizedModule q.primeCompl M) = Set.univ := by
  refine Set.eq_univ_of_forall fun P ↦ Module.mem_support_iff'.mpr ?_
  set p : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R (Localization.AtPrime q)) P
  obtain ⟨m, hm⟩ := Module.mem_support_iff'.mp (h ▸ Set.mem_univ p)
  refine ⟨LocalizedModule.mk m 1, fun x hxP hx ↦ ?_⟩
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj q.primeCompl x
  have ha : a ∉ p.asIdeal := fun ha ↦ hxP <| by
    rw [← Ideal.mul_unit_mem_iff_mem P.asIdeal (IsLocalization.map_units _ s), hs]
    exact Ideal.mem_comap.mp ha
  have hz : a • LocalizedModule.mk m (1 : q.primeCompl) = 0 := by
    rw [← algebraMap_smul (Localization.AtPrime q), ← hs, mul_comm, mul_smul, hx, smul_zero]
  rw [LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk (1 : q.primeCompl),
    LocalizedModule.mk_eq] at hz
  obtain ⟨u, hu⟩ := hz
  refine hm ((u : R) * a) (fun hmem ↦ (p.isPrime.mem_or_mem hmem).elim (fun h' ↦ ?_) ha) ?_
  · exact P.asIdeal.notMem_of_isUnit (IsLocalization.map_units _ u) (Ideal.mem_comap.mp h')
  · rw [mul_smul]
    simp only [one_smul, smul_zero] at hu
    exact hu

/-- If `R` has a finite Cohen–Macaulay module of full support, a maximal chain of primes from a
minimal prime to `𝔮` has length `height 𝔮`. -/
private theorem length_eq_height_last {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.IsCohenMacaulay R M) (hsupp : Module.support R M = Set.univ) (s : CovSeries R)
    (hmin : IsMin s.head) : (s.length : ℕ∞) = s.last.asIdeal.height := by
  set q : PrimeSpectrum R := s.last
  set Rq := Localization.AtPrime q.asIdeal
  set Mq := LocalizedModule q.asIdeal.primeCompl M
  have hsupp' : Module.support Rq Mq = Set.univ :=
    support_localizedModule_atPrime_eq_univ q.asIdeal hsupp
  have hCM : Module.IsMaximalCohenMacaulay Rq Mq :=
    (hM q (hsupp ▸ Set.mem_univ q)).trans
      (Module.supportDim_eq_ringKrullDim_of_support_eq_univ hsupp')
  set e := IsLocalization.AtPrime.primeSpectrumOrderIso Rq q.asIdeal
  set s' : CovSeries Rq :=
    ⟨s.length, fun i ↦ e.symm ⟨s i, covSeries_le_last s i⟩, fun i ↦
      (apply_covBy_apply_iff e.symm).mpr
        (CovBy.of_image (OrderEmbedding.subtype (· ∈ Set.Iic q)) (s.step i))⟩
  have h := hCM.length_eq_ringKrullDim_of_support_eq_univ hsupp' s'
    ((OrderIso.isMin_apply e.symm).mpr fun c hc ↦ hmin hc)
    ((OrderIso.isMax_apply e.symm).mpr fun c _ ↦ c.2)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal Rq] at h
  exact_mod_cast h

/-- If `R` has a finite Cohen–Macaulay module of full support, the length of a maximal chain of
primes is the difference of the heights of its two ends. -/
private theorem length_add_height_head_eq_height_last {R : Type u} [CommRing R]
    [IsNoetherianRing R] {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.IsCohenMacaulay R M) (hsupp : Module.support R M = Set.univ)
    (t : LTSeries (PrimeSpectrum R)) (htc : ∀ i : Fin t.length, t i.castSucc ⋖ t i.succ) :
    t.length + t.head.asIdeal.height.toNat = t.last.asIdeal.height.toNat := by
  obtain ⟨u, humin, hulast⟩ := exists_covSeries_isMin_head t.head
  have hhead : (⟨t.length, t.toFun, htc⟩ : CovSeries R).head = t.head := rfl
  have hlast : (⟨t.length, t.toFun, htc⟩ : CovSeries R).last = t.last := rfl
  have hu : (u.length : ℕ∞) = t.head.asIdeal.height := by
    rw [← hulast]; exact length_eq_height_last hM hsupp u humin
  have hsm := length_eq_height_last hM hsupp
    (u.smash ⟨t.length, t.toFun, htc⟩ (hulast.trans hhead.symm))
    (by rw [RelSeries.head_smash]; exact humin)
  rw [RelSeries.smash_length, RelSeries.last_smash, hlast] at hsm
  have h1 : t.head.asIdeal.height.toNat = u.length := by rw [← hu]; simp
  have h2 : t.last.asIdeal.height.toNat = u.length + t.length := by
    rw [← hsm, ENat.toNat_natCast]
  lia

/-- A Noetherian ring carrying a finite Cohen–Macaulay module of full support is catenary. -/
@[ega "0 16.5.12" "partial"]
private theorem isCatenary_of_isCohenMacaulay {R : Type u} [CommRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.IsCohenMacaulay R M) (hsupp : Module.support R M = Set.univ) :
    Ring.IsCatenary R := fun p q _ ↦
  ⟨⟨q.asIdeal.height.toNat, fun t _ htl ↦ length_le_toNat_height t htl⟩,
    q.asIdeal.height.toNat - p.asIdeal.height.toNat, fun t hth htl htc ↦ by
      have h := length_add_height_head_eq_height_last hM hsupp t htc
      rw [hth, htl] at h
      lia⟩

/-- If `Supp(M) = Spec(R)`, then `Supp(S ⊗_R M) = Spec(S)` for `S = R[x_i : i ∈ σ]`. -/
private theorem support_mvPolynomial_tensor_eq_univ {R : Type u} [CommRing R] {M : Type v}
    [AddCommGroup M] [Module R M] (σ : Type*) (h : Module.support R M = Set.univ) :
    Module.support (MvPolynomial σ R) (TensorProduct R (MvPolynomial σ R) M) = Set.univ := by
  refine Set.eq_univ_of_forall fun Q ↦ ?_
  set p : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R (MvPolynomial σ R)) Q
  obtain ⟨m, hm⟩ := Module.mem_support_iff'.mp (h ▸ Set.mem_univ p)
  refine Module.mem_support_iff'.mpr ⟨TensorProduct.mk R (MvPolynomial σ R) M 1 m,
    fun x hxQ hx ↦ hxQ ?_⟩
  have hx' : (TensorProduct.mk R (MvPolynomial σ R) M x) m = 0 := by
    rw [← hx]; simp [TensorProduct.smul_tmul']
  have hcoeff : ∀ i, x.coeff i ∈ p.asIdeal := fun i ↦ by
    by_contra hc
    refine hm _ hc ?_
    have := congrArg
      (fun z ↦ (TensorProduct.lid R M) ((MvPolynomial.lcoeff R i).rTensor M z)) hx'
    simpa using this
  have hmap : x ∈ Ideal.map (algebraMap R (MvPolynomial σ R)) p.asIdeal := by
    rw [MvPolynomial.algebraMap_eq]
    exact MvPolynomial.mem_map_C_iff.mpr hcoeff
  exact Ideal.map_comap_le hmap

end DCAG.CohenMacaulay.UniversallyCatenary

/-- Let `R` be a Noetherian ring with a finite Cohen–Macaulay module `M` with `Supp(M) = Spec(R)`.
Then every `R`-algebra of finite type is catenary. -/
@[stacks 00NM,
  ega "0 16.5.12" "local CM ring case",
  ega "IV 6.3.7" "CM ring itself",
  ega "IV 7.2.7" "universally catenary", sga "6 X 1.5" "Affine ambient case"]
theorem Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ {R : Type u}
    [CommRing R] [IsNoetherianRing R] {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hM : Module.IsCohenMacaulay R M)
    (hsupp : Module.support R M = Set.univ) :
    Ring.IsUniversallyCatenary R := by
  intro C _ _ _
  obtain ⟨n, f, hf⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType R C›
  refine Ring.IsCatenary.of_surjective (f := (f : MvPolynomial (Fin n) R →+* C)) hf ?_
  exact DCAG.CohenMacaulay.UniversallyCatenary.isCatenary_of_isCohenMacaulay
    (M := TensorProduct R (MvPolynomial (Fin n) R) M)
    (hM.mvPolynomial_of_isBaseChange (TensorProduct.isBaseChange R M _))
    (DCAG.CohenMacaulay.UniversallyCatenary.support_mvPolynomial_tensor_eq_univ _ hsupp)
