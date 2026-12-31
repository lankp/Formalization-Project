/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/FinitePresentationNearFlatPrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import Preliminaries.CommutativeAlgebra.Flat.ClosedSubset.DirectedColimit
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Mathlib
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocus
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatFibre

/-!
# Finite presentation near a prime at which a module is flat

Let `R → S` be of finite presentation, let `M` be a finite `S`-module and let `q` be a prime of `S`
at which `M` is flat over `R`. If `R` has finitely many weakly associated primes, then `M_g` is flat
over `R` and of finite presentation over `S_g` for some `g ∉ q`.

## Main results

* `Module.exists_finitePresentation_away_and_flat_away`: the result, if `M_q` is of finite
  presentation over `S_q`.

## References

* [Stacks Project, Tag 05IK](https://stacks.math.columbia.edu/tag/05IK)
* [Stacks Project, Tag 05I7](https://stacks.math.columbia.edu/tag/05I7)
* [Stacks Project, Tag 05IJ](https://stacks.math.columbia.edu/tag/05IJ)
-/

@[expose] public section

universe u v w

namespace DCAG.Flatness

section

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] {M : Type w} [AddCommGroup M]
  [Module S M] {M' : Type v} [AddCommGroup M'] [Module S M']

/-- Let `N` be an `S`-module and `g ∈ S`. If `g` lies in every weakly associated prime of `N`, then
every element of `N` is annihilated by a power of `g`. -/
private theorem exists_pow_smul_eq_zero_of_forall_mem_weakAss {g : S}
    (hg : ∀ p ∈ weakAss S M, g ∈ p.asIdeal) (m : M) : ∃ i : ℕ, g ^ i • m = 0 := by
  have hzero : ∀ y : LocalizedModule.Away g M, y = 0 := by
    rw [forall_eq_zero_iff_weaklyAssociatedPrimes_eq_empty (R := S)]
    refine Set.eq_empty_of_forall_notMem fun I hI ↦ ?_
    have hmem : (⟨I, hI.isPrime S _⟩ : PrimeSpectrum S) ∈ weakAss S (LocalizedModule.Away g M) := hI
    rw [← weakAss_inter_image_eq_weakAss_localizedModule (Submonoid.powers g)] at hmem
    obtain ⟨hw, hr⟩ := hmem
    rw [PrimeSpectrum.localization_comap_range (Localization (Submonoid.powers g))
      (Submonoid.powers g)] at hr
    exact Set.disjoint_left.mp hr (Submonoid.mem_powers g) (hg _ hw)
  obtain ⟨⟨_, i, rfl⟩, hs⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g)
    (LocalizedModule.mkLinearMap (Submonoid.powers g) M)).mp (hzero _)
  exact ⟨i, hs⟩

/-- Let `N` be a submodule of `M` with `N_q = 0`. If only finitely many weakly associated primes of
`M` do not contain `g₁ ∉ q`, then a multiple `g ∉ q` of `g₁` lies in every weakly associated prime
of `N`. -/
private theorem exists_dvd_forall_mem_weakAss {q : Ideal S} [q.IsPrime] {g₁ : S} (hg₁ : g₁ ∉ q)
    (hfin : {p ∈ weakAss S M | g₁ ∉ p.asIdeal}.Finite) (N : Submodule S M)
    (hN : ∀ n ∈ N, ∃ s ∉ q, s • n = 0) :
    ∃ g ∉ q, g₁ ∣ g ∧ ∀ p ∈ weakAss S N, g ∈ p.asIdeal := by
  classical
  have hfin' := hfin.subset (Set.sep_subset _ fun p ↦ ¬ p.asIdeal ≤ q)
  choose! x hx hxq using fun (p : PrimeSpectrum S) (hp : ¬ p.asIdeal ≤ q) ↦
    IsConcreteLE.not_le_iff_exists.mp hp
  refine ⟨g₁ * ∏ p ∈ hfin'.toFinset, x p, q.primeCompl.mul_mem hg₁ (q.primeCompl.prod_mem
    fun p hp ↦ hxq p (hfin'.mem_toFinset.mp hp).2), dvd_mul_right _ _, fun p ⟨n, hn⟩ ↦ ?_⟩
  by_cases hg₁p : g₁ ∈ p.asIdeal
  · exact p.asIdeal.mul_mem_right _ hg₁p
  have hpq : ¬ p.asIdeal ≤ q := fun h ↦ by
    obtain ⟨s, hs, hsn⟩ := hN n n.2
    exact hs (h (hn.1.2 ((Submodule.mem_annihilator_span_singleton n s).mpr (Subtype.ext hsn))))
  have hpM : p ∈ weakAss S M :=
    Module.weaklyAssociatedPrimes_subset_of_injective N.injective_subtype ⟨n, hn⟩
  exact p.asIdeal.mul_mem_left _ (p.asIdeal.mem_of_dvd
    (Finset.dvd_prod_of_mem x (hfin'.mem_toFinset.mpr ⟨⟨hpM, hg₁p⟩, hpq⟩)) (hx p hpq))

/-- Let `M` be finite and let `φ : M' → M` be an isomorphism at the prime `q`. Then `gM` lies in the
image of `φ` for some `g ∉ q`. -/
private theorem exists_forall_smul_mem_range [Module.Finite S M] (q : Ideal S) [q.IsPrime]
    (φ : M' →ₗ[S] M)
    [IsLocalizedModule q.primeCompl (LocalizedModule.mkLinearMap q.primeCompl M ∘ₗ φ)] :
    ∃ g ∉ q, ∀ m, g • m ∈ LinearMap.range φ := by
  classical
  have h (m : M) : ∃ s ∉ q, s • m ∈ LinearMap.range φ := by
    obtain ⟨⟨m', s⟩, hs⟩ := IsLocalizedModule.surj q.primeCompl
      (LocalizedModule.mkLinearMap q.primeCompl M ∘ₗ φ) (LocalizedModule.mkLinearMap _ M m)
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := q.primeCompl)
      (f := LocalizedModule.mkLinearMap q.primeCompl M) (x₁ := (s : S) • m) (x₂ := φ m')
      ((map_smul _ _ _).trans hs)
    exact ⟨t * s, (t * s).2, (t : S) • m', by rw [map_smul, mul_smul]; exact ht.symm⟩
  choose u hu hur using h
  obtain ⟨T, hT⟩ : (⊤ : Submodule S M).FG := Module.Finite.fg_top
  have hle : ⊤ ≤ (LinearMap.range φ).comap (LinearMap.lsmul S M (∏ m ∈ T, u m)) := by
    refine hT ▸ Submodule.span_le.mpr fun m hm ↦ ?_
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem u hm
    change (∏ m ∈ T, u m) • m ∈ LinearMap.range φ
    rw [hc, mul_comm, mul_smul]
    exact Submodule.smul_mem _ c (hur m)
  exact ⟨_, q.primeCompl.prod_mem fun m _ ↦ hu m, fun m ↦ hle (Submodule.mem_top (x := m))⟩

/-- If `φ : M' → M` is an isomorphism at the prime `q`, then every element of its kernel is
annihilated by some `s ∉ q`. -/
private theorem exists_smul_eq_zero_of_mem_ker (q : Ideal S) [q.IsPrime] (φ : M' →ₗ[S] M)
    [IsLocalizedModule q.primeCompl (LocalizedModule.mkLinearMap q.primeCompl M ∘ₗ φ)] {k : M'}
    (hk : k ∈ LinearMap.ker φ) : ∃ s ∉ q, s • k = 0 := by
  have h : (LocalizedModule.mkLinearMap q.primeCompl M ∘ₗ φ) k = 0 := by
    rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hk, map_zero]
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff q.primeCompl _).mp h
  exact ⟨s, s.2, hs⟩

/-- Let `φ : M' → M` be linear with `gM` in its image and with every element of its kernel
annihilated by a power of `g`. Then `M_g` is the localization of `M'` at the powers of `g`. -/
private theorem isLocalizedModule_powers_comp {g : S} (φ : M' →ₗ[S] M)
    (hsurj : ∀ m, g • m ∈ LinearMap.range φ) (hker : ∀ k, φ k = 0 → ∃ i : ℕ, g ^ i • k = 0) :
    IsLocalizedModule (Submonoid.powers g)
      (LocalizedModule.mkLinearMap (Submonoid.powers g) M ∘ₗ φ) := by
  refine IsLocalizedModule.Away.mk_of_addCommGroup (r := g)
    (IsLocalizedModule.Away.isUnit_algebraMap
      (LocalizedModule.mkLinearMap (Submonoid.powers g) M) g) (fun y ↦ ?_) fun k hk ↦ ?_
  · obtain ⟨n, m, hm⟩ := IsLocalizedModule.Away.surj
      (LocalizedModule.mkLinearMap (Submonoid.powers g) M) g y
    obtain ⟨m', hm'⟩ := hsurj m
    exact ⟨n + 1, m', by rw [pow_succ', mul_smul, hm, LinearMap.comp_apply, hm', map_smul]⟩
  · obtain ⟨⟨_, j, rfl⟩, hs⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g)
      (LocalizedModule.mkLinearMap (Submonoid.powers g) M)).mp hk
    obtain ⟨i, hi⟩ := hker (g ^ j • k) (by rw [map_smul]; exact hs)
    exact ⟨i + j, by rw [pow_add, mul_smul]; exact hi⟩

variable [Algebra R S] [Algebra.FinitePresentation R S] [Module R M'] [IsScalarTower R S M']
  [Module.FinitePresentation S M']

/-- If `M'` is of finite presentation over `S` and flat over `R` at `q`, then `M'_g` is flat over
`R` for all multiples `g` of some `g₁ ∉ q`. -/
private theorem exists_forall_dvd_flat_away (q : PrimeSpectrum S)
    (hq : Module.Flat R (LocalizedModule.AtPrime q.asIdeal M')) :
    ∃ g₁ ∉ q.asIdeal, ∀ g, g₁ ∣ g → Module.Flat R (LocalizedModule.Away g M') := by
  have hmem : q ∈ {q' : PrimeSpectrum S |
      Module.Flat R (LocalizedModule.AtPrime q'.asIdeal M')} := hq
  rw [PrimeSpectrum.eq_biUnion_of_isOpen
    (Module.isOpen_setOf_flat_localizedModule_atPrime (R := R) (S := S) (M := M'))] at hmem
  obtain ⟨g₁, hsub, hg₁⟩ := Set.mem_iUnion₂.mp hmem
  exact ⟨g₁, (PrimeSpectrum.mem_basicOpen g₁ q).mp hg₁, fun g hg ↦
    OpenFlatLocus.flat_localizedModule_away_of_forall_flat_atPrime g fun q' hq' ↦
      hsub ((PrimeSpectrum.mem_basicOpen g₁ q').mpr fun h ↦
        (PrimeSpectrum.mem_basicOpen g q').mp hq' (q'.asIdeal.mem_of_dvd hg h))⟩

/-- If `M'_g` is flat over `R` and `R` has finitely many weakly associated primes, then only
finitely many weakly associated primes of `M'` do not contain `g`. -/
private theorem finite_weakAss_notMem (hR : (weaklyAssociatedPrimes R R).Finite) (g : S)
    [Module.Flat R (LocalizedModule.Away g M')] :
    {p ∈ weakAss S M' | g ∉ p.asIdeal}.Finite := by
  have : Algebra.FinitePresentation S (Localization.Away g) :=
    IsLocalization.Away.finitePresentation g
  have : Algebra.FinitePresentation R (Localization.Away g) := .trans R S _
  have h : {p ∈ weakAss S M' | p ∈ Set.range (localizationComap (Submonoid.powers g))}.Finite := by
    rw [weakAss_inter_image_eq_weakAss_localizedModule, weakAss_localizedModule_eq_image]
    exact .image _ (DCAG.WeaklyAssociatedPrimes.finite_weakAss_iff.mpr
      (DCAG.WeaklyAssociatedPrimes.finite_weaklyAssociatedPrimes_of_flat_of_finitePresentation hR))
  refine h.subset fun p hp ↦ ⟨hp.1, ?_⟩
  rw [PrimeSpectrum.localization_comap_range (Localization (Submonoid.powers g))
    (Submonoid.powers g)]
  exact Set.disjoint_left.mpr fun _ ⟨n, hn⟩ hap ↦
    hp.2 (p.isPrime.mem_of_pow_mem n (by simpa [hn] using hap))

end

/-- Let `R → S` be of finite presentation, where `R` has finitely many weakly associated primes, and
let `q` be a prime of `S` at which a finite `S`-module `M` is flat over `R`. If `M_q` is of finite
presentation over `S_q`, then there is a `g ∉ q` such that `M_g` is of finite presentation over
`S_g` and flat over `R`. -/
theorem _root_.Module.exists_finitePresentation_away_and_flat_away (R : Type u) [CommRing R]
    (S : Type v) [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S] (M : Type w)
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M] [Module.Finite S M]
    (hR : (weaklyAssociatedPrimes R R).Finite) (q : PrimeSpectrum S)
    [Module.FinitePresentation (Localization.AtPrime q.asIdeal)
      (LocalizedModule.AtPrime q.asIdeal M)]
    (hq : Module.Flat R (LocalizedModule.AtPrime q.asIdeal M)) :
    ∃ g ∉ q.asIdeal,
      Module.FinitePresentation (Localization.Away g) (LocalizedModule.Away g M) ∧
        Module.Flat R (LocalizedModule.Away g M) := by
  obtain ⟨M', _, _, φ, _, _, hM'⟩ :=
    Module.exists_finite_isLocalizedModule_comp_atPrime (R := S) q.asIdeal
      (Localization.AtPrime q.asIdeal) (LocalizedModule.mkLinearMap q.asIdeal.primeCompl M)
  have := hM' inferInstance
  let : Module R M' := Module.compHom M' (algebraMap R S)
  have : IsScalarTower R S M' := .of_algebraMap_smul fun _ _ ↦ rfl
  -- `M'` is flat over `R` at `q`, because `φ_q` is an isomorphism
  obtain ⟨g₁, hg₁, hflat⟩ := exists_forall_dvd_flat_away (R := R) (M' := M') q
    (.of_linearEquiv ((IsLocalizedModule.linearEquiv q.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap q.asIdeal.primeCompl M')
      (LocalizedModule.mkLinearMap q.asIdeal.primeCompl M ∘ₗ φ)).restrictScalars R))
  obtain ⟨g₂, hg₂, hdvd, hker⟩ := exists_dvd_forall_mem_weakAss hg₁
    (have := hflat g₁ dvd_rfl; finite_weakAss_notMem hR g₁) (LinearMap.ker φ)
    fun k hk ↦ exists_smul_eq_zero_of_mem_ker q.asIdeal φ hk
  obtain ⟨g₃, hg₃, hsurj⟩ := exists_forall_smul_mem_range q.asIdeal φ
  have hloc := isLocalizedModule_powers_comp (g := g₂ * g₃) φ
    (fun m ↦ mul_smul g₂ g₃ m ▸ Submodule.smul_mem _ _ (hsurj m)) fun k hk ↦ by
      obtain ⟨i, hi⟩ := exists_pow_smul_eq_zero_of_forall_mem_weakAss hker ⟨k, hk⟩
      have hi : g₂ ^ i • k = 0 := congrArg Subtype.val hi
      exact ⟨i, by rw [mul_comm, mul_pow, mul_smul, hi, smul_zero]⟩
  have := hflat (g₂ * g₃) (hdvd.mul_right g₃)
  let e := IsLocalizedModule.linearEquiv (Submonoid.powers (g₂ * g₃))
    (LocalizedModule.mkLinearMap (.powers (g₂ * g₃)) M')
    (LocalizedModule.mkLinearMap (.powers (g₂ * g₃)) M ∘ₗ φ)
  exact ⟨g₂ * g₃, q.asIdeal.primeCompl.mul_mem hg₂ hg₃, FinitePresentation.of_isBaseChange _
    ((isLocalizedModule_iff_isBaseChange (Submonoid.powers (g₂ * g₃))
      (Localization.Away (g₂ * g₃)) _).mp hloc),
    .of_linearEquiv (e.restrictScalars R).symm⟩

end DCAG.Flatness
