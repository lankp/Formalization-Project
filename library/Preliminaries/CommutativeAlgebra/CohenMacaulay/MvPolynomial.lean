/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/MvPolynomial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.Equidimensional
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.ENatToNat
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Std.Tactic.BVDecide.Normalize.Prop
import Mathlib.Algebra.Polynomial.Module.TensorProduct

public import Preliminaries.CommutativeAlgebra.Sequence.BaseChange
public import Preliminaries.CommutativeAlgebra.Sequence.Regular.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Mathlib.RingTheory.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.RegularSequence.DimensionCriterion
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.CommutativeAlgebra.Depth.RingEquiv
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Preliminaries.MoreOnAlgebra.LocalizedEquiv
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Depth.Dimension

/-!
# Cohen–Macaulay modules over polynomial rings

## Main results

* `Module.IsCohenMacaulay.mvPolynomial_of_isBaseChange`: the base change of a finite Cohen–Macaulay
  module over a Noetherian ring to a polynomial ring in finitely many variables is Cohen–Macaulay.
* `Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial`: the local rings of a
  polynomial ring in finitely many variables over a Noetherian Cohen–Macaulay ring are
  Cohen–Macaulay.

## References

* [Stacks Project, Tag 0AAI](https://stacks.math.columbia.edu/tag/0AAI)
* [Stacks Project, Tag 00ND](https://stacks.math.columbia.edu/tag/00ND)
-/

@[expose] public section

section

universe u v

namespace DCAG.CohenMacaulay.PolynomialBaseChange

open TensorProduct

/-- Cohen–Macaulayness only depends on the isomorphism class of the module. -/
private lemma isCohenMacaulay_of_linearEquiv {A : Type*} [CommRing A] {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (Φ : M ≃ₗ[A] N)
    (hM : Module.IsCohenMacaulay A M) : Module.IsCohenMacaulay A N := by
  intro p hp
  have hp' : p ∈ Module.support A M := by rwa [Φ.support_eq]
  have h := hM p hp'
  rwa [Module.depth_eq_depth_of_linearEquiv _ (Module.localizedEquiv p.asIdeal.primeCompl Φ),
    Module.supportDim_eq_of_equiv (Module.localizedEquiv p.asIdeal.primeCompl Φ)] at h

/-- A bijective algebra map carries the multiplicative set of a prime of the source onto the
multiplicative set of the prime of the target above it. -/
private lemma algebraMapSubmonoid_primeCompl {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (hbij : Function.Bijective (algebraMap A B)) (q : Ideal B) [q.IsPrime] :
    Algebra.algebraMapSubmonoid B (q.comap (algebraMap A B)).primeCompl = q.primeCompl := by
  refine Submonoid.ext fun b ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact fun hb ↦ ha (Ideal.mem_comap.mpr hb)
  · intro hb
    obtain ⟨a, rfl⟩ := hbij.surjective b
    exact ⟨a, fun ha ↦ hb (Ideal.mem_comap.mp ha), rfl⟩

/-- Along a bijective algebra map, the localization of a module at a prime `q` of the target is also
its localization, as a module over the source, at the prime below `q`. -/
private lemma isLocalizedModule_restrictScalars {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (hbij : Function.Bijective (algebraMap A B)) (X : Type*) [AddCommGroup X]
    [Module A X] [Module B X] [IsScalarTower A B X] (q : Ideal B) [q.IsPrime] :
    IsLocalizedModule (q.comap (algebraMap A B)).primeCompl
      ((LocalizedModule.mkLinearMap q.primeCompl X).restrictScalars A) := by
  have :
    IsLocalizedModule (Algebra.algebraMapSubmonoid B (q.comap (algebraMap A B)).primeCompl)
      (LocalizedModule.mkLinearMap q.primeCompl X) := by
    rw [algebraMapSubmonoid_primeCompl hbij]
    infer_instance
  exact IsLocalizedModule.restrictScalars _ _

/-- Along a bijective algebra map, a prime `q` of the target lies in the support of `X` if and only
if the prime below it lies in the support of `X` over the source. -/
private lemma nontrivial_localizedModule_comap_iff {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (hbij : Function.Bijective (algebraMap A B)) (X : Type*) [AddCommGroup X]
    [Module A X] [Module B X] [IsScalarTower A B X] (q : Ideal B) [q.IsPrime] :
    Nontrivial (LocalizedModule (q.comap (algebraMap A B)).primeCompl X) ↔
      Nontrivial (LocalizedModule q.primeCompl X) := by
  have := isLocalizedModule_restrictScalars hbij X q
  have Ψ :=
    IsLocalizedModule.linearEquiv (q.comap (algebraMap A B)).primeCompl
      (LocalizedModule.mkLinearMap (q.comap (algebraMap A B)).primeCompl X)
      ((LocalizedModule.mkLinearMap q.primeCompl X).restrictScalars A)
  exact ⟨fun h ↦ Ψ.injective.nontrivial, fun h ↦ Ψ.symm.injective.nontrivial⟩

/-- The dimension of the support of a module is unchanged by restriction of scalars along a
bijective algebra map. -/
private lemma supportDim_eq_of_bijective_algebraMap {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (hbij : Function.Bijective (algebraMap A B)) (X : Type*) [AddCommGroup X]
    [Module A X] [Module B X] [IsScalarTower A B X] :
    Module.supportDim A X = Module.supportDim B X := by
  have hcoe : ((RingEquiv.ofBijective (algebraMap A B) hbij : A →+* B)) = algebraMap A B := rfl
  set E : PrimeSpectrum B ≃o PrimeSpectrum A :=
    PrimeSpectrum.comapEquiv (RingEquiv.ofBijective (algebraMap A B) hbij).symm with hE
  have hEapply : ∀ q : PrimeSpectrum B, E q = PrimeSpectrum.comap (algebraMap A B) q := by
    intro q
    rw [hE]
    simp only [PrimeSpectrum.comapEquiv_apply, RingEquiv.symm_symm]
    ext
    simp
  have hmem : ∀ q : PrimeSpectrum B, q ∈ Module.support B X ↔ E q ∈ Module.support A X := by
    intro q
    rw [Module.mem_support_iff, Module.mem_support_iff, hEapply q]
    exact (nontrivial_localizedModule_comap_iff hbij X q.asIdeal).symm
  refine
    (Order.krullDim_eq_of_orderIso (α := Module.support B X) (β := Module.support A X) ?_).symm
  refine ⟨⟨fun q ↦ ⟨E q.1, (hmem q.1).mp q.2⟩, fun p ↦ ⟨E.symm p.1, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact (hmem (E.symm p.1)).mpr (by simpa only [E.apply_symm_apply] using p.2)
  · intro q; ext1; simp
  · intro p; ext1; simp
  · intro a b
    simp only [Equiv.coe_fn_mk, ← Subtype.coe_le_coe, E.le_iff_le]

/-- The depth of the localization of a module at a prime is unchanged, along a bijective algebra
map, when computed over the source at the prime below. -/
private lemma depth_localizedModule_eq_of_bijective {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (hbij : Function.Bijective (algebraMap A B)) (X : Type*) [AddCommGroup X]
    [Module A X] [Module B X] [IsScalarTower A B X] (q : Ideal B) [q.IsPrime] :
    Module.depth (Localization.AtPrime (q.comap (algebraMap A B)))
          (IsLocalRing.maximalIdeal (Localization.AtPrime (q.comap (algebraMap A B))))
          (LocalizedModule (q.comap (algebraMap A B)).primeCompl X) =
        Module.depth (Localization.AtPrime q) (IsLocalRing.maximalIdeal (Localization.AtPrime q))
          (LocalizedModule q.primeCompl X) ∧
      Module.supportDim (Localization.AtPrime (q.comap (algebraMap A B)))
          (LocalizedModule (q.comap (algebraMap A B)).primeCompl X) =
        Module.supportDim (Localization.AtPrime q) (LocalizedModule q.primeCompl X) := by
  set p := q.comap (algebraMap A B) with hp
  set e : A ≃+* B := RingEquiv.ofBijective (algebraMap A B) hbij with he
  have hmapmon : Submonoid.map (e : A →* B) p.primeCompl = q.primeCompl :=
    algebraMapSubmonoid_primeCompl hbij q
  set E : Localization.AtPrime p ≃+* Localization.AtPrime q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime p) (Localization.AtPrime q) e
      hmapmon with
    hEdef
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    (E : Localization.AtPrime p →+* Localization.AtPrime q).toAlgebra
  let : Module (Localization.AtPrime p) (LocalizedModule q.primeCompl X) :=
    Module.compHom _ (E : Localization.AtPrime p →+* Localization.AtPrime q)
  have htower :
    IsScalarTower (Localization.AtPrime p) (Localization.AtPrime q)
      (LocalizedModule q.primeCompl X) :=
    ⟨fun a b x ↦ mul_smul (E a) b x⟩
  have hE (a : A) : E (algebraMap A (Localization.AtPrime p) a) =
      algebraMap B (Localization.AtPrime q) (algebraMap A B a) := by simp [hEdef, he]
  have htower2 : IsScalarTower A (Localization.AtPrime p) (LocalizedModule q.primeCompl X) :=
    ⟨fun a r x ↦ by
      change E (a • r) • x = a • (E r • x)
      rw [Algebra.smul_def, map_mul, mul_smul, hE, IsScalarTower.algebraMap_smul,
        IsScalarTower.algebraMap_smul]⟩
  have hbijE :
    Function.Surjective (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    E.surjective
  have := isLocalizedModule_restrictScalars hbij X q
  have Ψ :
    LocalizedModule p.primeCompl X ≃ₗ[Localization.AtPrime p] LocalizedModule q.primeCompl X :=
    (IsLocalizedModule.isBaseChange p.primeCompl (Localization.AtPrime p)
          (LocalizedModule.mkLinearMap p.primeCompl X)).equiv.symm.trans
      (IsLocalizedModule.isBaseChange p.primeCompl (Localization.AtPrime p)
          ((LocalizedModule.mkLinearMap q.primeCompl X).restrictScalars A)).equiv
  constructor
  · rw [Module.depth_eq_depth_of_linearEquiv _ Ψ, Module.depth_eq_depth_map_algebraMap hbijE]
    exact congrArg (Module.depth _ · _) (IsLocalRing.map_ringEquiv_maximalIdeal E)
  · rw [Module.supportDim_eq_of_equiv Ψ]
    exact supportDim_eq_of_bijective_algebraMap E.bijective _

/-- Cohen–Macaulayness is unchanged by restriction of scalars along a bijective algebra map. -/
private lemma isCohenMacaulay_of_bijective_algebraMap {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (hbij : Function.Bijective (algebraMap A B)) {X : Type*} [AddCommGroup X]
    [Module A X] [Module B X] [IsScalarTower A B X] (hX : Module.IsCohenMacaulay A X) :
    Module.IsCohenMacaulay B X := by
  intro q hq
  have hq' : PrimeSpectrum.comap (algebraMap A B) q ∈ Module.support A X := by
    rw [Module.mem_support_iff]
    rw [Module.mem_support_iff] at hq
    exact (nontrivial_localizedModule_comap_iff hbij X q.asIdeal).mpr hq
  have h := hX _ hq'
  obtain ⟨hdepth, hdim⟩ := depth_localizedModule_eq_of_bijective hbij X q.asIdeal
  rw [← hdepth, ← hdim]
  exact h

/-- Cohen–Macaulayness is carried along a ring isomorphism `e : A ≃+* B` together with an
additive isomorphism `φ : M ≃+ N` semilinear over `e`. -/
private lemma isCohenMacaulay_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] (φ : M ≃+ N)
    (hφ : ∀ (a : A) (m : M), φ (a • m) = e a • φ m) (hM : Module.IsCohenMacaulay A M) :
    Module.IsCohenMacaulay B N := by
  let : Algebra A B := (e : A →+* B).toAlgebra
  let : Module A N := Module.compHom N (e : A →+* B)
  have : IsScalarTower A B N := ⟨fun a b n ↦ mul_smul (e a) b n⟩
  have Φ : M ≃ₗ[A] N := { φ with map_smul' := hφ }
  have hbij : Function.Bijective (algebraMap A B) := e.bijective
  exact isCohenMacaulay_of_bijective_algebraMap hbij (isCohenMacaulay_of_linearEquiv Φ hM)

section KeyRegularElement

/-- If `h` acts regularly on `W` and a power of `v` annihilates `W`, then `h + v` acts regularly
on `W`. -/
private lemma isSMulRegular_add_of_pow_smul_eq_zero {T W : Type*} [CommRing T] [AddCommGroup W]
    [Module T W] {h v : T} (hreg : IsSMulRegular W h) {m : ℕ} (hv : ∀ w : W, v ^ m • w = 0) :
    IsSMulRegular W (h + v) := by
  have key : ∀ w : W, (h + v) • w = 0 → w = 0 := by
    intro w hw
    rw [add_smul] at hw
    have hhv : h • w = -(v • w) := eq_neg_of_add_eq_zero_left hw
    have step : ∀ n : ℕ, h ^ n • w = (-v) ^ n • w := by
      intro n
      induction n with
      | zero => simp
      | succ n
        ih =>
        have e1 : h ^ (n + 1) • w = -(v • ((-v) ^ n • w)) := by
          rw [pow_succ, mul_smul, hhv, smul_neg, ← mul_smul, mul_comm (h ^ n) v, mul_smul, ih]
        have e2 : (-v) ^ (n + 1) • w = -(v • ((-v) ^ n • w)) := by
          rw [pow_succ, mul_smul, neg_smul, smul_neg, ← mul_smul, mul_comm ((-v) ^ n) v, mul_smul]
        rw [e1, e2]
    have hzero : h ^ m • w = 0 := by rw [step m, neg_pow, mul_smul, hv, smul_zero]
    exact (hreg.pow m) (by simpa using hzero)
  exact isSMulRegular_iff_right_eq_zero_of_smul.mpr key

/-- A polynomial of degree at most `k` whose `k`-th coefficient acts regularly on `P` acts
regularly on `P[X]`. -/
private lemma isSMulRegular_polynomialModule_of_natDegree_le {A : Type*} [CommRing A] {P : Type*}
    [AddCommGroup P] [Module A P] {h : Polynomial A} {k : ℕ} (hdeg : h.natDegree ≤ k)
    (hreg : IsSMulRegular P (h.coeff k)) : IsSMulRegular (PolynomialModule A P) h := by
  have key : ∀ w : PolynomialModule A P, h • w = 0 → w = 0 := by
    intro w hw
    by_contra hne
    have hne' : w.coeff ≠ 0 := fun hc ↦ hne (PolynomialModule.coeff_injective (by simpa using hc))
    have hsupp : w.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne'
    set d := w.coeff.support.max' hsupp with hd
    have hdmem : w.coeff d ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
    have hgt : ∀ j, d < j → w.coeff j = 0 := by
      intro j hj
      refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
      exact absurd (Finset.le_max' _ j hmem) (by lia)
    have hcoeff : (h • w).coeff (k + d) = h.coeff k • w.coeff d := by
      rw [PolynomialModule.smul_apply]
      refine Finset.sum_eq_single_of_mem (k, d) (by simp) ?_
      rintro ⟨i, j⟩ hij hne2
      have hsum : i + j = k + d := by simpa using hij
      rcases lt_trichotomy i k with hik | hik | hik
      · rw [hgt j (by lia), smul_zero]
      · exact absurd (Prod.ext_iff.mpr ⟨hik, by lia⟩) hne2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hik), zero_smul]
    rw [hw] at hcoeff
    simp only [PolynomialModule.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
    exact hdmem (hreg (by simpa using hcoeff.symm))
  exact isSMulRegular_iff_right_eq_zero_of_smul.mpr key

/-- A polynomial all of whose coefficients lie in an ideal annihilating `P` annihilates `P[X]`. -/
private lemma smul_eq_zero_of_forall_coeff_mem {A : Type*} [CommRing A] {P : Type*}
    [AddCommGroup P] [Module A P] {J : Ideal A} (hJ : ∀ a ∈ J, ∀ p : P, a • p = 0)
    {f : Polynomial A} (hf : ∀ i, f.coeff i ∈ J) (w : PolynomialModule A P) : f • w = 0 := by
  ext n
  simp only [PolynomialModule.smul_apply, PolynomialModule.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply]
  exact Finset.sum_eq_zero fun x _ ↦ hJ _ (hf x.1) _

/-- If every coefficient of `v` lies in `J`, every coefficient of `v ^ m` lies in `J ^ m`. -/
private lemma coeff_pow_mem_pow {A : Type*} [CommRing A] {J : Ideal A} {v : Polynomial A}
    (hv : ∀ i, v.coeff i ∈ J) : ∀ (m i : ℕ), (v ^ m).coeff i ∈ J ^ m := by
  intro m
  induction m with
  | zero =>
    intro i; simp
  | succ m ih =>
    intro i
    rw [show v ^ (m + 1) = v ^ m * v from pow_succ v m, Polynomial.coeff_mul, pow_succ]
    exact Ideal.sum_mem _ fun x _ ↦ Ideal.mul_mem_mul (ih x.1) (hv x.2)

/-- Let `P` be an `A`-module annihilated by `J ^ m` and let `g` be a polynomial with a coefficient
`g.coeff k` acting regularly on `P` and all higher coefficients in `J`. Then `g` acts regularly on
`P[X] = ⨁_{n ≥ 0} P · X ^ n`. -/
private lemma isSMulRegular_polynomialModule_of_forall_gt_coeff_mem {A : Type*} [CommRing A]
    {P : Type*} [AddCommGroup P] [Module A P] {J : Ideal A} {m : ℕ}
    (hJ : ∀ a ∈ J ^ m, ∀ p : P, a • p = 0) {g : Polynomial A} {k : ℕ}
    (hreg : IsSMulRegular P (g.coeff k)) (hlt : ∀ i, k < i → g.coeff i ∈ J) :
    IsSMulRegular (PolynomialModule A P) g := by
  set h : Polynomial A := ∑ i ∈ Finset.range (k + 1), Polynomial.monomial i (g.coeff i) with hh
  have hcoeff : ∀ n, h.coeff n = if n ≤ k then g.coeff n else 0 := by
    intro n
    rw [hh, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' (Finset.range (k + 1)) n fun i ↦ g.coeff i]
    simp
  have hdeg : h.natDegree ≤ k :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by simp [hcoeff n, Nat.not_le.mpr hn]
  have hvmem : ∀ i, (g - h).coeff i ∈ J := by
    intro i
    rw [Polynomial.coeff_sub, hcoeff i]
    by_cases hik : i ≤ k
    · simp [hik]
    · simpa [hik] using hlt i (by lia)
  have hv : ∀ w : PolynomialModule A P, (g - h) ^ m • w = 0 := fun w ↦
    smul_eq_zero_of_forall_coeff_mem hJ (coeff_pow_mem_pow hvmem m) w
  have hgh : IsSMulRegular (PolynomialModule A P) h :=
    isSMulRegular_polynomialModule_of_natDegree_le hdeg (by simpa [hcoeff k] using hreg)
  simpa using isSMulRegular_add_of_pow_smul_eq_zero hgh hv

/-- A prime `𝔮` of `A[X]` other than `𝔭A[X]`, for `𝔭 = 𝔮 ∩ A`, contains a polynomial `g` with a
coefficient `g.coeff k ∉ 𝔭` such that `g.coeff i ∈ 𝔭` for all `i > k`. -/
private lemma exists_mem_coeff_notMem_and_forall_gt_coeff_mem {A : Type*} [CommRing A]
    (𝔮 : Ideal (Polynomial A))
    (hne :
      Ideal.map (Polynomial.C : A →+* Polynomial A) (𝔮.comap (Polynomial.C : A →+* Polynomial A)) ≠
        𝔮) :
    ∃ g ∈ 𝔮,
      ∃ k : ℕ,
        g.coeff k ∉ 𝔮.comap (Polynomial.C : A →+* Polynomial A) ∧
          ∀ i, k < i → g.coeff i ∈ 𝔮.comap (Polynomial.C : A →+* Polynomial A) := by
  classical
  set 𝔭 : Ideal A := 𝔮.comap (Polynomial.C : A →+* Polynomial A) with hp
  have hle : Ideal.map (Polynomial.C : A →+* Polynomial A) 𝔭 ≤ 𝔮 := fun q hq ↦
    Ideal.polynomial_mem_ideal_of_coeff_mem_ideal 𝔮 q (Ideal.mem_map_C_iff.mp hq)
  obtain ⟨g, hg, hgn⟩ :=
    IsConcreteLE.not_le_iff_exists.mp
      (fun hsub : 𝔮 ≤ Ideal.map (Polynomial.C : A →+* Polynomial A) 𝔭 ↦
        hne (le_antisymm hle hsub))
  obtain ⟨i, hi⟩ : ∃ i, g.coeff i ∉ 𝔭 := by
    by_contra hc
    exact hgn (Ideal.mem_map_C_iff.mpr (by simpa using hc))
  have hib : i ≤ g.natDegree := by
    by_contra hc
    exact
      hi
        (by
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by lia)]; exact Submodule.zero_mem _)
  refine ⟨g, hg, Nat.findGreatest (fun j ↦ g.coeff j ∉ 𝔭) g.natDegree, ?_, ?_⟩
  · exact Nat.findGreatest_spec (P := fun j ↦ g.coeff j ∉ 𝔭) hib hi
  · intro j hj
    by_cases hjd : j ≤ g.natDegree
    · exact not_not.mp (Nat.findGreatest_is_greatest hj hjd)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by lia)]; exact Submodule.zero_mem _

end KeyRegularElement

section FiberDimension

/-- The prime `𝔭A[X]` of `A[X]` contracts to `𝔭`. -/
private lemma comap_C_map_C {A : Type*} [CommRing A] (𝔭 : Ideal A) :
    (Ideal.map (Polynomial.C : A →+* Polynomial A) 𝔭).comap (Polynomial.C : A →+* Polynomial A) =
      𝔭 := by
  refine le_antisymm (fun a ha ↦ ?_) fun a ha ↦ Ideal.mem_map_of_mem _ ha
  simpa using (Ideal.mem_map_C_iff.mp ha) 0

/-- If `𝔯 ⊆ 𝔮` are primes of `A[X]` with the same contraction `𝔭` to `A` and `𝔯` is not the generic
point `𝔭A[X]` of the fiber, then `𝔯 = 𝔮`. -/
@[ega "IV 5.5.3" "partial"]
private lemma eq_of_le_of_comap_C_eq {A : Type*} [CommRing A] {𝔭 : Ideal A} [h𝔭 : 𝔭.IsPrime]
    {𝔯 𝔮 : Ideal (Polynomial A)} [𝔯.IsPrime] [𝔮.IsPrime]
    (h𝔯 : 𝔯.comap (Polynomial.C : A →+* Polynomial A) = 𝔭)
    (h𝔮 : 𝔮.comap (Polynomial.C : A →+* Polynomial A) = 𝔭) (hle : 𝔯 ≤ 𝔮)
    (hne : Ideal.map (Polynomial.C : A →+* Polynomial A) 𝔭 ≠ 𝔯) : 𝔯 = 𝔮 := by
  have hmapC : (Ideal.map (Polynomial.C : A →+* Polynomial A) 𝔭).IsPrime :=
    Ideal.isPrime_map_C_of_isPrime
  set p : PrimeSpectrum A := ⟨𝔭, h𝔭⟩ with hp
  have hCalg : (Polynomial.C : A →+* Polynomial A) = algebraMap A (Polynomial A) := rfl
  set F := (PrimeSpectrum.comap (algebraMap A (Polynomial A)) ⁻¹' {p}) with hF
  have hdim : Order.krullDim F ≤ 1 := by
    rw [hF, Order.krullDim_eq_of_orderIso (PrimeSpectrum.preimageOrderIsoFiber A (Polynomial A) p),
      ← ringKrullDim, ←
      ringKrullDim_eq_of_ringEquiv (polyEquivTensor A (p.asIdeal.ResidueField)).toRingEquiv]
    exact
      Ring.krullDimLE_iff.mp
        (inferInstance : Ring.KrullDimLE 1 (Polynomial p.asIdeal.ResidueField))
  have h0 : Ideal.map (Polynomial.C : A →+* Polynomial A) 𝔭 ≤ 𝔯 :=
    Ideal.map_le_iff_le_comap.mpr (h𝔯 ▸ le_refl 𝔭)
  have hmem (I : Ideal (Polynomial A)) [hI : I.IsPrime]
      (h : I.comap (Polynomial.C : A →+* Polynomial A) = 𝔭) : (⟨I, hI⟩ : PrimeSpectrum _) ∈ F :=
    PrimeSpectrum.ext h
  rcases Order.krullDim_le_one_iff.mp hdim ⟨_, hmem 𝔯 h𝔯⟩ with h | h
  · have h1 := h.eq_of_le (b := ⟨_, hmem _ (comap_C_map_C 𝔭)⟩) h0
    exact absurd (congrArg (fun x : F ↦ x.1.asIdeal) h1) hne
  · exact congrArg (fun x : F ↦ x.1.asIdeal) (h.eq_of_le (b := ⟨_, hmem 𝔮 h𝔮⟩) hle)

end FiberDimension

section SystemOfParameters

/-- A finite module of support dimension `0` over a Noetherian local ring is killed by a
power of the maximal ideal. -/
private theorem exists_pow_maximalIdeal_smul_eq_zero_of_supportDim_eq_zero {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hsupp : Module.supportDim R M = (0 : WithBot ℕ∞)) :
    ∃ m : ℕ, ∀ a ∈ IsLocalRing.maximalIdeal R ^ m, ∀ x : M, a • x = 0 := by
  have hrad : IsLocalRing.maximalIdeal R ≤ (Module.annihilator R M).radical := by
    rw [← PrimeSpectrum.zeroLocus_subset_zeroLocus_iff, ← Module.support_eq_zeroLocus,
      support_of_supportDim_eq_zero R M hsupp]
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  exact ⟨m, fun a ha x ↦ Module.mem_annihilator.mp (hm ha) x⟩

/-- A finite nonzero module `M` over a Noetherian local ring satisfying
`depth_𝔪(M) = dim Supp(M) = d` admits an `M`-regular sequence `f_1, …, f_d` in `𝔪` of length
exactly `d` whose quotient `M/(f_1, …, f_d)M` is annihilated by a power of `𝔪`. -/
private theorem exists_isRegular_length_eq_and_pow_maximalIdeal_smul_eq_zero {R : Type*}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M] (d : ℕ) (hd : Module.supportDim R M = (d : WithBot ℕ∞))
    (hCM : (Module.depth R (IsLocalRing.maximalIdeal R) M : WithBot ℕ∞) = Module.supportDim R M) :
    ∃ rs : List R,
      rs.length = d ∧
        (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
        RingTheory.Sequence.IsRegular M rs ∧
        ∃ m : ℕ,
          ∀ a ∈ IsLocalRing.maximalIdeal R ^ m,
            ∀ x : M ⧸ (Ideal.ofList rs • (⊤ : Submodule R M)), a • x = 0 := by
  obtain ⟨rs, hmem, hreg, hlen⟩ :=
    (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append
      (IsLocalRing.maximalIdeal R) M).2 (Module.maximalIdeal_smul_top_ne_top M) [] (by simp)
      (.nil R M)
  rw [List.nil_append] at hreg hlen
  have hrs : rs.length = d := by
    rw [hd, ← hlen] at hCM; exact_mod_cast hCM
  have : Nontrivial (M ⧸ (Ideal.ofList rs • (⊤ : Submodule R M))) :=
    Submodule.Quotient.nontrivial_iff.mpr fun h ↦ hreg.2 h.symm
  refine ⟨rs, hrs, hmem, hreg, exists_pow_maximalIdeal_smul_eq_zero_of_supportDim_eq_zero ?_⟩
  obtain ⟨e, he⟩ :=
    Module.exists_supportDim_eq_natCast R (M ⧸ (Ideal.ofList rs • (⊤ : Submodule R M)))
  have h := Module.supportDim_add_length_eq_supportDim_of_isRegular rs hreg
  rw [he, hd, hrs] at h
  rw [he]
  have : e + d = d := by exact_mod_cast h
  norm_cast
  lia

end SystemOfParameters

section LocalizationTransport

/-- The coefficients of the image of a polynomial under `PolynomialModule.map`. -/
private lemma coeff_map {A : Type*} [CommRing A] {M V : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup V] [Module A V] (g : M →ₗ[A] V) (x : PolynomialModule A M) (n : ℕ) :
    (PolynomialModule.map A g x).coeff n = g (x.coeff n) :=
  rfl

/-- If `M₁` is the localization of `M` at `T₁` and `M₂` the localization of `M₁` at a larger
submonoid `T₂`, then `M₂` is the localization of `M` at `T₂`. -/
private lemma isLocalizedModule_comp_of_le {R : Type*} [CommRing R] {T₁ T₂ : Submonoid R}
    (hT : T₁ ≤ T₂) {M M₁ M₂ : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (f : M →ₗ[R] M₁) (g : M₁ →ₗ[R] M₂) [IsLocalizedModule T₁ f]
    [IsLocalizedModule T₂ g] : IsLocalizedModule T₂ (g ∘ₗ f)
    where
  map_units t := IsLocalizedModule.map_units g t
  surj y := by
    obtain ⟨⟨x₁, t⟩, ht⟩ := IsLocalizedModule.surj T₂ g y
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj T₁ f x₁
    refine ⟨⟨x, ⟨(s : R) * (t : R), mul_mem (hT s.2) t.2⟩⟩, ?_⟩
    simp only [Submonoid.smul_def, LinearMap.coe_comp, Function.comp_apply] at ht hs ⊢
    rw [mul_smul, ht, ← map_smul, hs]
  exists_of_eq {x₁ x₂} e := by
    simp only [LinearMap.coe_comp, Function.comp_apply] at e
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := T₂) (f := g) e
    simp only [Submonoid.smul_def] at ht
    obtain ⟨s, hs⟩ :=
      IsLocalizedModule.exists_of_eq (S := T₁) (f := f) (x₁ := (t : R) • x₁) (x₂ := (t : R) • x₂)
        (by
          rw [map_smul, map_smul]; exact ht)
    simp only [Submonoid.smul_def] at hs
    exact
      ⟨⟨(s : R) * (t : R), mul_mem (hT s.2) t.2⟩, by
        simp only [Submonoid.smul_def]
        rw [mul_smul, mul_smul, hs]⟩

/-- If `V` is the localization of `M` at a submonoid `S` of `A`, then `V[X]` is the localization of
`M[X]` at `S`, the localization being taken coefficientwise. -/
private lemma isLocalizedModule_polynomialModule_map {A : Type*} [CommRing A] (S : Submonoid A)
    {M V : Type*} [AddCommGroup M] [Module A M] [AddCommGroup V] [Module A V] (f : M →ₗ[A] V)
    [IsLocalizedModule S f] : IsLocalizedModule S (PolynomialModule.map (R := A) A f) :=
  IsLocalizedModule.of_linearEquiv S
    (Finsupp.mapRange.linearMap f ∘ₗ (PolynomialModule.coeffLinearEquiv A A).toLinearMap)
    (PolynomialModule.coeffLinearEquiv A A).symm

/-- `PolynomialModule.map`, as an `A[X]`-linear map. -/
private noncomputable def polyMapₗ {A : Type*} [CommRing A] {M V : Type*} [AddCommGroup M]
    [Module A M] [AddCommGroup V] [Module A V] (f : M →ₗ[A] V) :
    PolynomialModule A M →ₗ[Polynomial A] PolynomialModule A V :=
  { PolynomialModule.map A f with
    map_smul' := fun p q ↦ by simpa using PolynomialModule.map_smul (R' := A) f p q }

/-- `V[X]` is the localization of `M[X]` at the image in `A[X]` of a submonoid `S` of `A`, as
`A[X]`-modules. -/
private lemma isLocalizedModule_polyMapₗ {A : Type*} [CommRing A] (S : Submonoid A) {M V : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup V] [Module A V] (f : M →ₗ[A] V)
    [IsLocalizedModule S f] :
    IsLocalizedModule (Algebra.algebraMapSubmonoid (Polynomial A) S) (polyMapₗ f) := by
  have : IsLocalizedModule S ((polyMapₗ f).restrictScalars A) :=
    isLocalizedModule_polynomialModule_map S f
  exact IsLocalizedModule.of_restrictScalars S (polyMapₗ f)

/-- The constants `C s` with `s ∉ 𝔮 ∩ A` avoid `𝔮`. -/
private lemma algebraMapSubmonoid_primeCompl_le {A : Type*} [CommRing A] (𝔮 : Ideal (Polynomial A))
    [𝔮.IsPrime] [(𝔮.comap (Polynomial.C : A →+* Polynomial A)).IsPrime] :
    Algebra.algebraMapSubmonoid (Polynomial A)
        (𝔮.comap (Polynomial.C : A →+* Polynomial A)).primeCompl ≤
      𝔮.primeCompl := by
  rintro _ ⟨s, hs, rfl⟩
  exact fun h ↦ hs (Ideal.mem_comap.mpr h)

/-- With `𝔭 = 𝔮 ∩ A` and `V = M_𝔭`, the localization of `M[X]` at a prime `𝔮` of `A[X]` is the
localization of `V[X]` at `𝔮`, as modules over `A[X]_𝔮`. -/
private noncomputable def localizedPolynomialModuleEquiv {A : Type*} [CommRing A] {M V : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup V] [Module A V] (𝔮 : Ideal (Polynomial A))
    [𝔮.IsPrime] (f : M →ₗ[A] V) [(𝔮.comap (Polynomial.C : A →+* Polynomial A)).IsPrime]
    [IsLocalizedModule (𝔮.comap (Polynomial.C : A →+* Polynomial A)).primeCompl f] :
    LocalizedModule 𝔮.primeCompl (PolynomialModule A M) ≃ₗ[Localization.AtPrime 𝔮]
      LocalizedModule 𝔮.primeCompl (PolynomialModule A V) :=
  haveI :
    IsLocalizedModule
      (Algebra.algebraMapSubmonoid (Polynomial A)
        (𝔮.comap (Polynomial.C : A →+* Polynomial A)).primeCompl)
      (polyMapₗ f) :=
    isLocalizedModule_polyMapₗ _ f
  haveI :
    IsLocalizedModule 𝔮.primeCompl
      (LocalizedModule.mkLinearMap 𝔮.primeCompl (PolynomialModule A V) ∘ₗ polyMapₗ f) :=
    isLocalizedModule_comp_of_le (algebraMapSubmonoid_primeCompl_le 𝔮) _ _
  (IsLocalizedModule.isBaseChange 𝔮.primeCompl (Localization.AtPrime 𝔮)
        (LocalizedModule.mkLinearMap 𝔮.primeCompl (PolynomialModule A M))).equiv.symm.trans
    (IsLocalizedModule.isBaseChange 𝔮.primeCompl (Localization.AtPrime 𝔮)
        (LocalizedModule.mkLinearMap 𝔮.primeCompl (PolynomialModule A V) ∘ₗ polyMapₗ f)).equiv

end LocalizationTransport

section CohenMacaulayCriterion

/-- Let `R` be a Noetherian local ring and `N` a finite nonzero `R`-module. If `rs` is an
`N`-regular sequence in the maximal ideal whose quotient `N/rsN` has support of dimension `0`, then
`depth_𝔪(N) = dim Supp(N)`. -/
@[ega "0 16.5.7" "more general"]
private lemma depth_eq_supportDim_of_isRegular_of_supportDim_quot_eq_zero {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Nontrivial N] {rs : List R}
    (hmem : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) (hreg : RingTheory.Sequence.IsRegular N rs)
    (hquot :
      Module.supportDim R (N ⧸ (Ideal.ofList rs • (⊤ : Submodule R N))) = (0 : WithBot ℕ∞)) :
    (Module.depth R (IsLocalRing.maximalIdeal R) N : WithBot ℕ∞) = Module.supportDim R N := by
  have h := Module.supportDim_add_length_eq_supportDim_of_isRegular rs hreg
  rw [hquot, zero_add] at h
  refine le_antisymm (Module.depth_le_supportDim R _ N (Module.maximalIdeal_smul_top_ne_top N)) ?_
  rw [← h]
  exact_mod_cast Module.le_depth_of_isRegular _ hmem hreg

/-- `M[X]` is a finite `A[X]`-module when `M` is a finite `A`-module. -/
private lemma finite_polynomialModule {A : Type*} [CommRing A] (M : Type*) [AddCommGroup M]
    [Module A M] [Module.Finite A M] : Module.Finite (Polynomial A) (PolynomialModule A M) :=
  Module.Finite.equiv (PolynomialModule.polynomialTensorProductLEquivPolynomialModule A M)

/-- A constant acting regularly on `V` acts regularly on `V[X]`. -/
private lemma isSMulRegular_polynomialModule_C {A : Type*} [CommRing A] {V : Type*}
    [AddCommGroup V] [Module A V] {a : A} (h : IsSMulRegular V a) :
    IsSMulRegular (PolynomialModule A V) (Polynomial.C a) :=
  isSMulRegular_polynomialModule_of_natDegree_le (k := 0) (by simp) (by simpa using h)

end CohenMacaulayCriterion

/-- An element carrying `V` into a submodule `Q` annihilates `V ⧸ Q`. -/
private lemma smul_eq_zero_quotient {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V]
    [Module R V] {Q : Submodule R V} {a : R} (h : ∀ x : V, a • x ∈ Q) (p : V ⧸ Q) : a • p = 0 := by
  obtain ⟨x, rfl⟩ := Q.mkQ_surjective p
  exact (Submodule.Quotient.mk_eq_zero _).mpr (h x)

section PolynomialModuleQuotient

variable {A : Type*} [CommRing A] {V : Type*} [AddCommGroup V] [Module A V]

/-- Every element of `V[X]` is the sum of its homogeneous parts. -/
private lemma sum_single_coeff (x : PolynomialModule A V) :
    ∑ n ∈ x.coeff.support, PolynomialModule.single A n (x.coeff n) = x := by
  refine PolynomialModule.coeff_injective (Finsupp.ext fun n ↦ ?_)
  rw [PolynomialModule.coeff_sum]
  simp [PolynomialModule.coeff_single, Finsupp.single_apply]

/-- A homogeneous element of `V[X]` whose coefficient lies in `JV` lies in `J[X]V[X]`. -/
private lemma single_mem_map_C_smul_top (J : Ideal A) (n : ℕ) {w : V}
    (hw : w ∈ (J • ⊤ : Submodule A V)) :
    PolynomialModule.single A n w ∈
      ((J.map (Polynomial.C : A →+* Polynomial A)) • ⊤ :
        Submodule (Polynomial A) (PolynomialModule A V)) := by
  refine Submodule.smul_induction_on hw ?_ ?_
  · intro a ha v _
    have h :
      PolynomialModule.single A n (a • v) = (Polynomial.C a) • PolynomialModule.single A n v := by
      rw [PolynomialModule.single_smul, ←
        algebraMap_smul (Polynomial A) a (PolynomialModule.single A n v)]
      rfl
    rw [h]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) Submodule.mem_top
  · intro x y hx hy
    rw [PolynomialModule.single_add]
    exact Submodule.add_mem _ hx hy

/-- An element of `V[X]` all of whose coefficients lie in `JV` lies in `J[X]V[X]`. -/
private lemma mem_map_C_smul_top_of_forall_coeff_mem (J : Ideal A) {x : PolynomialModule A V}
    (hx : ∀ n, x.coeff n ∈ (J • ⊤ : Submodule A V)) :
    x ∈
      ((J.map (Polynomial.C : A →+* Polynomial A)) • ⊤ :
        Submodule (Polynomial A) (PolynomialModule A V)) := by
  rw [← sum_single_coeff x]
  exact Submodule.sum_mem _ fun n _ ↦ single_mem_map_C_smul_top J n (hx n)

/-- The isomorphism `V[X] ⧸ J[X]V[X] ≃ (V ⧸ JV)[X]`. -/
private noncomputable def polynomialModuleQuotEquiv (J : Ideal A) :
    (PolynomialModule A V ⧸
        ((J.map (Polynomial.C : A →+* Polynomial A)) • ⊤ :
          Submodule (Polynomial A) (PolynomialModule A V))) ≃ₗ[Polynomial A]
      PolynomialModule A (V ⧸ (J • ⊤ : Submodule A V)) := by
  set g : V →ₗ[A] (V ⧸ (J • ⊤ : Submodule A V)) := (J • (⊤ : Submodule A V)).mkQ with hg
  set F := polyMapₗ (A := A) g with hF
  have hsurj : Function.Surjective F := by
    intro y
    induction y using PolynomialModule.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨x₁, rfl⟩ := h₁
      obtain ⟨x₂, rfl⟩ := h₂
      exact ⟨x₁ + x₂, map_add _ _ _⟩
    | single i m =>
      obtain ⟨v, rfl⟩ := (J • (⊤ : Submodule A V)).mkQ_surjective m
      exact ⟨PolynomialModule.single A i v, PolynomialModule.map_single A g i v⟩
  have hJkill : ∀ a ∈ J, ∀ p : V ⧸ (J • ⊤ : Submodule A V), a • p = 0 := fun a ha ↦
    smul_eq_zero_quotient fun _ ↦ Submodule.smul_mem_smul ha Submodule.mem_top
  have hker :
    LinearMap.ker F =
      ((J.map (Polynomial.C : A →+* Polynomial A)) • ⊤ :
        Submodule (Polynomial A) (PolynomialModule A V)) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.smul_le.mpr fun a ha x _ ↦ ?_)
    · refine mem_map_C_smul_top_of_forall_coeff_mem J fun n ↦ ?_
      have h0 : g (x.coeff n) = 0 := by
        rw [← coeff_map g x n]
        exact congrArg (fun w ↦ PolynomialModule.coeff w n) (LinearMap.mem_ker.mp hx)
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    · rw [LinearMap.mem_ker, map_smul]
      exact smul_eq_zero_of_forall_coeff_mem hJkill (Ideal.mem_map_C_iff.mp ha) _
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (F.quotKerEquivOfSurjective hsurj)

/-- A `V`-regular sequence in `A` stays weakly regular on `V[X]` after applying `C`. -/
private lemma isWeaklyRegular_polynomialModule_map_C {as : List A}
    (h : RingTheory.Sequence.IsWeaklyRegular V as) :
    RingTheory.Sequence.IsWeaklyRegular (PolynomialModule A V)
      (as.map (Polynomial.C : A →+* Polynomial A)) := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff] at h ⊢
  intro i hi
  have hlen : i < as.length := by simpa using hi
  rw [List.getElem_map, ← List.map_take, ← Ideal.map_ofList]
  exact
    ((polynomialModuleQuotEquiv (V := V) (Ideal.ofList (as.take i))).isSMulRegular_congr _).mpr
      (isSMulRegular_polynomialModule_C (h i hlen))

/-- An element acting invertibly on `V` acts regularly on every quotient `V ⧸ JV`. -/
private lemma isSMulRegular_quotient_smul_top_of_isUnit (J : Ideal A) {c : A}
    (hc : IsUnit (algebraMap A (Module.End A V) c)) :
    IsSMulRegular (V ⧸ (J • ⊤ : Submodule A V)) c := by
  have hbij : Function.Bijective (algebraMap A (Module.End A V) c) := by
    rw [← Module.End.isUnit_iff]; exact hc
  set e : V ≃ₗ[A] V := LinearEquiv.ofBijective (algebraMap A (Module.End A V) c) hbij with he
  have heapp : ∀ x : V, e x = c • x := fun x ↦ rfl
  have hmap : Submodule.map (e : V →ₗ[A] V) (J • ⊤) = (J • ⊤ : Submodule A V) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  have key : ∀ x : V, c • x ∈ (J • ⊤ : Submodule A V) → x ∈ (J • ⊤ : Submodule A V) := by
    intro x hx
    rw [← heapp x, ← hmap] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact e.injective hxy ▸ hy
  have key2 : ∀ w : V ⧸ (J • ⊤ : Submodule A V), c • w = 0 → w = 0 := by
    intro w hw
    obtain ⟨x, rfl⟩ := (J • (⊤ : Submodule A V)).mkQ_surjective w
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hw
    exact (Submodule.Quotient.mk_eq_zero _).mpr (key x hw)
  exact isSMulRegular_iff_right_eq_zero_of_smul.mpr key2

/-- If every coefficient of `f` carries `V` into `JV`, then `f` carries `V[X]` into
`J[X]V[X]`. -/
private lemma smul_mem_map_C_smul_top (J : Ideal A) {f : Polynomial A}
    (hf : ∀ (i : ℕ) (v : V), f.coeff i • v ∈ (J • ⊤ : Submodule A V)) (x : PolynomialModule A V) :
    f • x ∈
      ((J.map (Polynomial.C : A →+* Polynomial A)) • ⊤ :
        Submodule (Polynomial A) (PolynomialModule A V)) := by
  refine mem_map_C_smul_top_of_forall_coeff_mem J fun n ↦ ?_
  rw [PolynomialModule.smul_apply]
  exact Submodule.sum_mem _ fun y _ ↦ hf _ _

end PolynomialModuleQuotient

section ClearDenominators

open scoped Pointwise

/-- Weak regularity only depends on a sequence up to unit multiples of its members. -/
private lemma isWeaklyRegular_of_forall₂_unit_mul {R : Type*} [CommRing R] {ss rs : List R}
    (h : List.Forall₂ (fun s r ↦ ∃ u : Rˣ, s = (u : R) * r) ss rs) :
    ∀ {V : Type*} [AddCommGroup V] [Module R V],
      RingTheory.Sequence.IsWeaklyRegular V rs → RingTheory.Sequence.IsWeaklyRegular V ss := by
  induction h with
  | nil =>
    intro V _ _ _; simp
  | @cons s r ss' rs' hu hrest ih =>
    intro V _ _ hr
    obtain ⟨u, rfl⟩ := hu
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hr ⊢
    have heq : ((u : R) * r) • (⊤ : Submodule R V) = r • (⊤ : Submodule R V) := by
      rw [← Submodule.ideal_span_singleton_smul, ← Submodule.ideal_span_singleton_smul,
        Ideal.span_singleton_mul_left_unit u.isUnit]
    refine ⟨(u.isUnit.isSMulRegular V).mul hr.1, ?_⟩
    exact ih (((Submodule.quotEquivOfEq _ _ heq).isWeaklyRegular_congr rs').mpr hr.2)

variable {A : Type*} [CommRing A] {A' : Type*} [CommRing A'] [Algebra A A'] {V : Type*}
  [AddCommGroup V] [Module A V] [Module A' V] [IsScalarTower A A' V]

/-- `IV` is stable under the scalars of the larger ring. -/
private lemma smul_mem_smul_top (I : Ideal A) (c : A') {x : V} (hx : x ∈ (I • ⊤ : Submodule A V)) :
    c • x ∈ (I • ⊤ : Submodule A V) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha v _
    rw [smul_comm]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · intro y z hy hz
    rw [smul_add]
    exact Submodule.add_mem _ hy hz

/-- An element of `(IA')V` lies in `IV`. -/
private lemma mem_smul_top_of_mem_map_smul_top (I : Ideal A) {x : V}
    (hx : x ∈ ((I.map (algebraMap A A')) • ⊤ : Submodule A' V)) : x ∈ (I • ⊤ : Submodule A V) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr w _
    rw [Ideal.map] at hr
    induction hr using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      rw [algebraMap_smul]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    | zero => simp
    | add y z _ _ hy hz =>
      rw [add_smul]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [smul_eq_mul, mul_smul]; exact smul_mem_smul_top I c hy
  · intro y z hy hz
    exact Submodule.add_mem _ hy hz

end ClearDenominators

section SupportDimZero

/-- A module whose support is a single point has support dimension `0`. -/
private lemma supportDim_eq_zero_of_forall_mem_support_eq {R : Type*} [CommRing R] [IsLocalRing R]
    {W : Type*} [AddCommGroup W] [Module R W] [Nontrivial W]
    (h : ∀ q ∈ Module.support R W, q.asIdeal = IsLocalRing.maximalIdeal R) :
    Module.supportDim R W = 0 := by
  have hne : Module.supportDim R W ≠ ⊥ := Module.supportDim_ne_bot_of_nontrivial R W
  have : Subsingleton (Module.support R W) :=
    ⟨fun a b ↦ Subtype.ext (PrimeSpectrum.ext (by rw [h a.1 a.2, h b.1 b.2]))⟩
  rw [Module.supportDim] at hne ⊢
  have : Nonempty (Module.support R W) := Order.krullDim_ne_bot_iff.mp hne
  exact Order.krullDim_eq_zero

/-- If `𝔮` is the only prime of `S` contained in `𝔮` and containing the annihilator of `W`, then
the localization of `W` at `𝔮` has support dimension `0`. -/
private lemma supportDim_localizedModule_eq_zero {S : Type*} [CommRing S] (𝔮 : Ideal S) [𝔮.IsPrime]
    (W : Type*) [AddCommGroup W] [Module S W] [Nontrivial (LocalizedModule 𝔮.primeCompl W)]
    (h : ∀ 𝔯 : Ideal S, 𝔯.IsPrime → 𝔯 ≤ 𝔮 → Module.annihilator S W ≤ 𝔯 → 𝔯 = 𝔮) :
    Module.supportDim (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl W) = 0 := by
  refine supportDim_eq_zero_of_forall_mem_support_eq fun 𝔫 h𝔫 ↦ ?_
  have h𝔫p := 𝔫.2
  have hann :
    Module.annihilator (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl W) ≤ 𝔫.asIdeal :=
    Module.annihilator_le_of_mem_support h𝔫
  have hcomap :
    Module.annihilator S W ≤ 𝔫.asIdeal.comap (algebraMap S (Localization.AtPrime 𝔮)) := by
    intro a ha
    refine Ideal.mem_comap.mpr (hann (Module.mem_annihilator.mpr fun x ↦ ?_))
    induction x using LocalizedModule.induction_on with
    | _ w s =>
      rw [algebraMap_smul, LocalizedModule.smul'_mk, Module.mem_annihilator.mp ha w]
      exact LocalizedModule.zero_mk s
  have hle : 𝔫.asIdeal.comap (algebraMap S (Localization.AtPrime 𝔮)) ≤ 𝔮 :=
    (Ideal.comap_mono (IsLocalRing.le_maximalIdeal h𝔫p.ne_top)).trans_eq
      Localization.AtPrime.under_maximalIdeal
  have heq := h _ (Ideal.comap_isPrime _ _) hle hcomap
  exact congrArg PrimeSpectrum.asIdeal
    (PrimeSpectrum.localization_comap_injective (Localization.AtPrime 𝔮) 𝔮.primeCompl
      (a₁ := 𝔫) (a₂ := IsLocalRing.closedPoint _)
      (PrimeSpectrum.ext (heq.trans Localization.AtPrime.under_maximalIdeal.symm)))

end SupportDimZero

section Descent

/-- Two lists whose members agree up to units generate the same ideal. -/
private lemma ofList_eq_of_forall₂_unit_mul {R : Type*} [CommRing R] {ss rs : List R}
    (h : List.Forall₂ (fun s r ↦ ∃ u : Rˣ, s = (u : R) * r) ss rs) :
    Ideal.ofList ss = Ideal.ofList rs := by
  induction h with
  | nil => rfl
  | @cons s r ss' rs' hu hrest ih =>
    obtain ⟨u, rfl⟩ := hu
    rw [Ideal.ofList_cons, Ideal.ofList_cons, ih, Ideal.span_singleton_mul_left_unit u.isUnit]

/-- Every list in the maximal ideal of `A_𝔭` agrees, up to units, with the image of a list in
`𝔭`. -/
private lemma exists_forall₂_unit_mul {A : Type*} [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime]
    (rs : List (Localization.AtPrime 𝔭))
    (hrs : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭)) :
    ∃ as : List A, (∀ a ∈ as, a ∈ 𝔭) ∧
      List.Forall₂ (fun s r ↦ ∃ u : (Localization.AtPrime 𝔭)ˣ, s = (u : Localization.AtPrime 𝔭) * r)
        (as.map (algebraMap A (Localization.AtPrime 𝔭))) rs := by
  induction rs with
  | nil => exact ⟨[], by simp, .nil⟩
  | cons r rs ih =>
    obtain ⟨as, has, h⟩ := ih fun r hr ↦ hrs r (List.mem_cons_of_mem _ hr)
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl r
    have ha := (IsLocalization.AtPrime.mk'_mem_maximal_iff _ 𝔭 a s).mp (hrs _ List.mem_cons_self)
    refine ⟨a :: as, List.forall_mem_cons.mpr ⟨ha, has⟩,
      .cons ⟨(IsLocalization.map_units _ s).unit, ?_⟩ h⟩
    rw [IsUnit.unit_spec, mul_comm]
    exact (IsLocalization.mk'_spec _ a s).symm

/-- A finite module over a Noetherian ring whose localization at `𝔭` is nonzero and satisfies
`depth = dim Supp` admits a weakly regular sequence on `M_𝔭` consisting of elements of `𝔭`, whose
quotient is annihilated by a power of `𝔭`. -/
private theorem exists_isWeaklyRegular_mem_of_isCohenMacaulay_atPrime {A : Type*} [CommRing A]
    [IsNoetherianRing A] (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (𝔭 : Ideal A) [𝔭.IsPrime] [Nontrivial (LocalizedModule 𝔭.primeCompl M)]
    (hCM :
      (Module.depth (Localization.AtPrime 𝔭) (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭))
            (LocalizedModule 𝔭.primeCompl M) :
          WithBot ℕ∞) =
        Module.supportDim (Localization.AtPrime 𝔭) (LocalizedModule 𝔭.primeCompl M)) :
    ∃ (as : List A) (m : ℕ),
      (∀ a ∈ as, a ∈ 𝔭) ∧
        RingTheory.Sequence.IsWeaklyRegular (LocalizedModule 𝔭.primeCompl M) as ∧
        ∀ a ∈ 𝔭 ^ m,
          ∀ x : LocalizedModule 𝔭.primeCompl M,
            a • x ∈ (Ideal.ofList as • ⊤ : Submodule A (LocalizedModule 𝔭.primeCompl M)) := by
  obtain ⟨d, hd⟩ :=
    Module.exists_supportDim_eq_natCast (Localization.AtPrime 𝔭) (LocalizedModule 𝔭.primeCompl M)
  obtain ⟨rs, -, hrsmem, hrsreg, mm, hmm⟩ :=
    exists_isRegular_length_eq_and_pow_maximalIdeal_smul_eq_zero d hd hCM
  obtain ⟨as, has, hforall₂⟩ := exists_forall₂_unit_mul 𝔭 rs hrsmem
  refine ⟨as, mm, has, ?_, ?_⟩
  · exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (S := Localization.AtPrime 𝔭)
      (LocalizedModule 𝔭.primeCompl M) as).mp
        (isWeaklyRegular_of_forall₂_unit_mul hforall₂ hrsreg.toIsWeaklyRegular)
  · intro a ha x
    have hmapa :
      algebraMap A (Localization.AtPrime 𝔭) a ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ mm := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 (Localization.AtPrime 𝔭), ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ ha
    have hzero := hmm _ hmapa (Submodule.mkQ _ x)
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, algebraMap_smul] at hzero
    refine mem_smul_top_of_mem_map_smul_top (A' := Localization.AtPrime 𝔭) (Ideal.ofList as) ?_
    rwa [Ideal.map_ofList, ofList_eq_of_forall₂_unit_mul hforall₂]

end Descent

section OneVariable

/-- Let `(f₁, …, f_d) V` contain `J V`. If all coefficients of `f ∈ A[X]` lie in `J`, then `f`
annihilates `V[X]/Q` for every submodule `Q` that contains `(f₁, …, f_d) V[X]`. -/
private lemma mem_annihilator_of_forall_coeff_mem {A : Type*} [CommRing A] {V : Type*}
    [AddCommGroup V] [Module A V] {as : List A} {J : Ideal A}
    (hann : ∀ a ∈ J, ∀ x : V, a • x ∈ (Ideal.ofList as • ⊤ : Submodule A V))
    {Q : Submodule (Polynomial A) (PolynomialModule A V)}
    (hQ : Ideal.ofList (as.map (Polynomial.C : A →+* Polynomial A)) • ⊤ ≤ Q) {f : Polynomial A}
    (hf : ∀ i, f.coeff i ∈ J) :
    f ∈ Module.annihilator (Polynomial A) (PolynomialModule A V ⧸ Q) := by
  refine Module.mem_annihilator.mpr (smul_eq_zero_quotient fun x ↦ hQ ?_)
  rw [← Ideal.map_ofList]
  exact smul_mem_map_C_smul_top (Ideal.ofList as) (fun i v ↦ hann _ (hf i) v) x

/-- Let `q` be a prime of `A[X]` lying over `𝔭` and `g ∈ q` a polynomial with a coefficient outside
`𝔭`. A prime `𝔯 ⊆ q` that contains `g` and every polynomial with coefficients in `𝔭 ^ m` is `q`. -/
private lemma eq_of_le_of_forall_coeff_mem {A : Type*} [CommRing A]
    {q 𝔯 : Ideal (Polynomial A)} [q.IsPrime] [h𝔯 : 𝔯.IsPrime] {𝔭 : Ideal A} [𝔭.IsPrime]
    (h𝔭 : q.comap (Polynomial.C : A →+* Polynomial A) = 𝔭) {g : Polynomial A} {k m : ℕ}
    (hgk : g.coeff k ∉ 𝔭) (hle : 𝔯 ≤ q) (hg : g ∈ 𝔯)
    (hann : ∀ f : Polynomial A, (∀ i, f.coeff i ∈ 𝔭 ^ m) → f ∈ 𝔯) : 𝔯 = q := by
  have hcomap : 𝔯.comap (Polynomial.C : A →+* Polynomial A) = 𝔭 := by
    refine le_antisymm (h𝔭 ▸ Ideal.comap_mono hle) fun a ha ↦ ?_
    refine Ideal.mem_comap.mpr (h𝔯.mem_of_pow_mem m (hann _ fun i ↦ ?_))
    rw [← Polynomial.C_pow, Polynomial.coeff_C]
    split_ifs
    exacts [Ideal.pow_mem_pow ha m, zero_mem _]
  exact eq_of_le_of_comap_C_eq hcomap h𝔭 hle fun h ↦ hgk (Ideal.mem_map_C_iff.mp (h ▸ hg) k)

/-- Let `q` be a prime of `A[X]` lying over `𝔭`, let `V` be an `A`-module on which every `c ∉ 𝔭`
acts invertibly, and let `f₁, …, f_d ∈ 𝔭` be a weakly regular sequence on `V` whose quotient is
annihilated by `𝔭 ^ m`. Then `q` contains a weakly regular sequence `g₁, …, g_e` on `V[X]` such that
no prime strictly below `q` contains the annihilator of `V[X]/(g₁, …, g_e)`. -/
private lemma exists_isWeaklyRegular_polynomialModule {A : Type*} [CommRing A]
    [IsNoetherianRing A] {q : Ideal (Polynomial A)} [q.IsPrime] {𝔭 : Ideal A} [𝔭.IsPrime]
    (h𝔭 : q.comap (Polynomial.C : A →+* Polynomial A) = 𝔭) (V : Type*) [AddCommGroup V]
    [Module A V] {as : List A} {m : ℕ} (hasmem : ∀ a ∈ as, a ∈ 𝔭)
    (hasreg : RingTheory.Sequence.IsWeaklyRegular V as)
    (hann : ∀ a ∈ 𝔭 ^ m, ∀ x : V, a • x ∈ (Ideal.ofList as • ⊤ : Submodule A V))
    (hunit : ∀ c ∉ 𝔭, IsUnit (algebraMap A (Module.End A V) c)) :
    ∃ bs : List (Polynomial A), (∀ b ∈ bs, b ∈ q) ∧
      RingTheory.Sequence.IsWeaklyRegular (PolynomialModule A V) bs ∧
      ∀ 𝔯 : Ideal (Polynomial A), 𝔯.IsPrime → 𝔯 ≤ q →
        Module.annihilator (Polynomial A) (PolynomialModule A V ⧸
          (Ideal.ofList bs • (⊤ : Submodule (Polynomial A) (PolynomialModule A V)))) ≤ 𝔯 →
        𝔯 = q := by
  have hasq : ∀ b ∈ as.map (Polynomial.C : A →+* Polynomial A), b ∈ q := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact Ideal.mem_comap.mp (h𝔭.symm ▸ hasmem a ha)
  have hbs₀ := isWeaklyRegular_polynomialModule_map_C (V := V) hasreg
  by_cases hcase : Ideal.map (Polynomial.C : A →+* Polynomial A) 𝔭 = q
  · refine ⟨_, hasq, hbs₀, fun 𝔯 h𝔯 hle hAnn ↦ le_antisymm hle fun y hy ↦ ?_⟩
    refine h𝔯.mem_of_pow_mem m (hAnn (mem_annihilator_of_forall_coeff_mem hann le_rfl ?_))
    rw [← Ideal.mem_map_C_iff, Ideal.map_pow, hcase]
    exact Ideal.pow_mem_pow hy m
  · obtain ⟨g, hgq, k, hgk, hglt⟩ :=
      exists_mem_coeff_notMem_and_forall_gt_coeff_mem q (by rwa [h𝔭])
    rw [h𝔭] at hgk hglt
    refine ⟨as.map (Polynomial.C : A →+* Polynomial A) ++ [g], ?_, ?_, fun 𝔯 h𝔯 hle hAnn ↦ ?_⟩
    · simpa [or_imp, forall_and, hgq] using hasq
    · rw [RingTheory.Sequence.isWeaklyRegular_append_iff,
        RingTheory.Sequence.isWeaklyRegular_singleton_iff, ← Ideal.map_ofList]
      refine ⟨hbs₀, ((polynomialModuleQuotEquiv (Ideal.ofList as)).isSMulRegular_congr g).mpr ?_⟩
      exact isSMulRegular_polynomialModule_of_forall_gt_coeff_mem
        (fun a ha ↦ smul_eq_zero_quotient (hann a ha))
        (isSMulRegular_quotient_smul_top_of_isUnit (Ideal.ofList as) (hunit _ hgk)) hglt
    · rw [Ideal.ofList_append] at hAnn
      refine eq_of_le_of_forall_coeff_mem h𝔭 hgk hle (hAnn ?_) fun f hf ↦ hAnn
        (mem_annihilator_of_forall_coeff_mem hann (Submodule.smul_mono_left le_sup_left) hf)
      exact Module.mem_annihilator.mpr (smul_eq_zero_quotient fun x ↦ Submodule.smul_mem_smul
        (Ideal.mem_sup_right (by simp [Ideal.ofList_cons])) Submodule.mem_top)

/-- Let `𝔮` be a prime of `A[X]` lying over `𝔭`, let `V` be an `A`-module on which every `c ∉ 𝔭`
acts invertibly, and let `f_1, …, f_d ∈ 𝔭` be a weakly regular sequence on `V` whose quotient is
annihilated by `𝔭 ^ m`. Then `V[X]_𝔮` satisfies `depth = dim Supp`. -/
private theorem depth_eq_supportDim_polynomialModule_localized {A : Type*} [CommRing A]
    [IsNoetherianRing A] {q : Ideal (Polynomial A)} [q.IsPrime] {𝔭 : Ideal A} [𝔭.IsPrime]
    (h𝔭 : q.comap (Polynomial.C : A →+* Polynomial A) = 𝔭) (V : Type*) [AddCommGroup V]
    [Module A V] [Nontrivial (LocalizedModule q.primeCompl (PolynomialModule A V))]
    [Module.Finite (Localization.AtPrime q) (LocalizedModule q.primeCompl (PolynomialModule A V))]
    {as : List A} {m : ℕ} (hasmem : ∀ a ∈ as, a ∈ 𝔭)
    (hasreg : RingTheory.Sequence.IsWeaklyRegular V as)
    (hann : ∀ a ∈ 𝔭 ^ m, ∀ x : V, a • x ∈ (Ideal.ofList as • ⊤ : Submodule A V))
    (hunit : ∀ c ∉ 𝔭, IsUnit (algebraMap A (Module.End A V) c)) :
    (Module.depth (Localization.AtPrime q) (IsLocalRing.maximalIdeal (Localization.AtPrime q))
          (LocalizedModule q.primeCompl (PolynomialModule A V)) :
        WithBot ℕ∞) =
      Module.supportDim (Localization.AtPrime q)
        (LocalizedModule q.primeCompl (PolynomialModule A V)) := by
  obtain ⟨bs, hbsq, hbsreg, hbsann⟩ :=
    exists_isWeaklyRegular_polynomialModule h𝔭 V hasmem hasreg hann hunit
  have hrsmem :
    ∀ r ∈ bs.map (algebraMap (Polynomial A) (Localization.AtPrime q)),
      r ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
    intro r hr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q (Localization.AtPrime q)]
    exact Ideal.mem_map_of_mem _ (hbsq b hb)
  have hwreg :
    RingTheory.Sequence.IsWeaklyRegular (LocalizedModule q.primeCompl (PolynomialModule A V))
      (bs.map (algebraMap (Polynomial A) (Localization.AtPrime q))) :=
    RingTheory.Sequence.IsWeaklyRegular.of_flat_of_isBaseChange
      (IsLocalizedModule.isBaseChange q.primeCompl (Localization.AtPrime q)
        (LocalizedModule.mkLinearMap q.primeCompl (PolynomialModule A V)))
      hbsreg
  have hreg := (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hrsmem).mpr hwreg
  refine depth_eq_supportDim_of_isRegular_of_supportDim_quot_eq_zero hrsmem hreg ?_
  let Θ := LocalizedModule.quotientOfListSMulTopEquiv q.primeCompl (PolynomialModule A V) bs
  have := Submodule.Quotient.nontrivial_iff.mpr fun hc ↦ hreg.2 hc.symm
  have := Θ.injective.nontrivial
  rw [Module.supportDim_eq_of_equiv Θ]
  exact supportDim_localizedModule_eq_zero q _ hbsann

end OneVariable

/-- If `M` is a finite Cohen–Macaulay module over a Noetherian ring `A`, then the `A[X]`-module
`M[X] = ⨁_{n ≥ 0} M · X ^ n` is Cohen–Macaulay. -/
@[ega "IV 6.11.9" "partial", ega "IV 6.3.6" "special case", ega "IV 7.5.3" "(iii), special case"]
private theorem isCohenMacaulay_polynomialModule {A : Type*} [CommRing A] [IsNoetherianRing A]
    (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hM : Module.IsCohenMacaulay A M) :
    Module.IsCohenMacaulay (Polynomial A) (PolynomialModule A M) := by
  intro 𝔮 h𝔮
  let 𝔭 : Ideal A := 𝔮.asIdeal.comap (Polynomial.C : A →+* Polynomial A)
  have h𝔭 : 𝔭.IsPrime := Ideal.comap_isPrime _ _
  have : Nontrivial (LocalizedModule 𝔮.asIdeal.primeCompl (PolynomialModule A M)) :=
    Module.mem_support_iff.mp h𝔮
  have : Module.Finite (Polynomial A) (PolynomialModule A M) := finite_polynomialModule M
  let f := LocalizedModule.mkLinearMap 𝔭.primeCompl M
  let Φ := localizedPolynomialModuleEquiv 𝔮.asIdeal f
  have := Module.Finite.equiv Φ
  have := Φ.injective.nontrivial
  have : Nontrivial (LocalizedModule 𝔭.primeCompl M) := by
    refine not_subsingleton_iff_nontrivial.mp fun h ↦ not_subsingleton
      (LocalizedModule 𝔮.asIdeal.primeCompl
        (PolynomialModule A (LocalizedModule 𝔭.primeCompl M))) inferInstance
  obtain ⟨as, m, hasmem, hasreg, hann⟩ := exists_isWeaklyRegular_mem_of_isCohenMacaulay_atPrime M 𝔭
    (hM ⟨𝔭, h𝔭⟩ (Module.mem_support_iff.mpr this))
  rw [Module.depth_eq_depth_of_linearEquiv _ Φ, Module.supportDim_eq_of_equiv Φ]
  exact depth_eq_supportDim_polynomialModule_localized rfl _ hasmem hasreg hann fun c hc ↦
    IsLocalizedModule.map_units f (⟨c, hc⟩ : 𝔭.primeCompl)

/-- Cohen–Macaulayness of `P ⊗[R] M` is carried along an algebra isomorphism `P ≃ₐ[R] S`. -/
private lemma isCohenMacaulay_tensor_of_algEquiv {R P S M : Type*} [CommRing R] [CommRing P]
    [CommRing S] [Algebra R P] [Algebra R S] [AddCommGroup M] [Module R M] (e : P ≃ₐ[R] S)
    (h : Module.IsCohenMacaulay P (P ⊗[R] M)) : Module.IsCohenMacaulay S (S ⊗[R] M) := by
  refine isCohenMacaulay_of_ringEquiv e.toRingEquiv
    (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl R M)).toAddEquiv ?_ h
  intro a x
  induction x with
  | tmul p m => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The base change of a finite Cohen–Macaulay module over a Noetherian ring `A` to an
`A`-algebra `S` isomorphic to `A[X]` is Cohen–Macaulay. -/
@[ega "IV 6.11.9" "special case", ega "IV 6.3.6" "special case"]
private theorem isCohenMacaulay_of_isBaseChange_polynomial {A : Type*} [CommRing A]
    [IsNoetherianRing A] {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M] {S : Type*}
    [CommRing S] [Algebra A S] (e : Polynomial A ≃ₐ[A] S) {N : Type*} [AddCommGroup N] [Module A N]
    [Module S N] [IsScalarTower A S N] {f : M →ₗ[A] N} (hf : IsBaseChange S f)
    (hM : Module.IsCohenMacaulay A M) : Module.IsCohenMacaulay S N := by
  refine
    isCohenMacaulay_of_linearEquiv hf.equiv
      (isCohenMacaulay_tensor_of_algEquiv e
        (isCohenMacaulay_of_linearEquiv
          (PolynomialModule.polynomialTensorProductLEquivPolynomialModule A M).symm
          (isCohenMacaulay_polynomialModule M hM)))

/-- If `A` is an `R`-algebra, the base change of `M` to `A` is Cohen–Macaulay and `S` is a
polynomial ring in one variable over `A`, then the base change of `M` to `S` is Cohen–Macaulay. -/
@[ega "IV 6.11.9" "special case"]
private lemma isCohenMacaulay_tensor_of_polynomial_algEquiv {R : Type*} [CommRing R] {A : Type*}
    [CommRing A] [IsNoetherianRing A] [Algebra R A] {S : Type*} [CommRing S] [Algebra R S]
    [Algebra A S] [IsScalarTower R A S] (e : Polynomial A ≃ₐ[A] S) {M : Type*} [AddCommGroup M]
    [Module R M] [Module.Finite R M] (h : Module.IsCohenMacaulay A (A ⊗[R] M)) :
    Module.IsCohenMacaulay S (S ⊗[R] M) :=
  isCohenMacaulay_of_linearEquiv (TensorProduct.AlgebraTensorModule.cancelBaseChange R A S S M)
    (isCohenMacaulay_of_isBaseChange_polynomial e (TensorProduct.isBaseChange A (A ⊗[R] M) S) h)

/-- The base change of a finite Cohen–Macaulay module over a Noetherian ring `R` to
`MvPolynomial (Fin n) R` is Cohen–Macaulay. -/
private theorem isCohenMacaulay_tensor_mvPolynomial_fin :
    ∀ (n : ℕ) {R : Type u} [CommRing R] [IsNoetherianRing R] {M : Type v} [AddCommGroup M]
      [Module R M] [Module.Finite R M],
      Module.IsCohenMacaulay R M →
        Module.IsCohenMacaulay (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R ⊗[R] M) := by
  intro n
  induction n with
  | zero =>
    intro R _ _ M _ _ _ hM
    refine
      isCohenMacaulay_of_ringEquiv (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toRingEquiv
        (((TensorProduct.lid R M).symm.trans
            (TensorProduct.congr (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toLinearEquiv
              (LinearEquiv.refl R M))).toAddEquiv)
        ?_ hM
    intro a m
    simp [TensorProduct.smul_tmul', Algebra.smul_def]
  | succ n ih =>
    intro R _ _ M _ _ _ hM
    let e : Polynomial (MvPolynomial (Fin n) R) ≃ₐ[R] MvPolynomial (Fin (n + 1)) R :=
      (MvPolynomial.finSuccEquiv R n).symm
    let _ : Algebra (MvPolynomial (Fin n) R) (MvPolynomial (Fin (n + 1)) R) :=
      ((e : Polynomial (MvPolynomial (Fin n) R) →+* MvPolynomial (Fin (n + 1)) R).comp
          (Polynomial.C :
            MvPolynomial (Fin n) R →+* Polynomial (MvPolynomial (Fin n) R))).toAlgebra
    have _ : IsScalarTower R (MvPolynomial (Fin n) R) (MvPolynomial (Fin (n + 1)) R) := by
      refine IsScalarTower.of_algebraMap_eq fun r ↦ ?_
      have h := e.commutes r
      simpa [RingHom.algebraMap_toAlgebra, e] using h.symm
    exact
      isCohenMacaulay_tensor_of_polynomial_algEquiv
        (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun a ↦ rfl) (ih hM)

/-- **Stacks 0AAI.** Let `M` be a finite Cohen–Macaulay module over a Noetherian ring `R`. Then the
base change of `M` to a polynomial ring over `R` in finitely many variables is Cohen–Macaulay. -/
@[stacks 0AAI,
  ega "IV 6.3.6",
  ega "IV 6.11.9" "more general"]
theorem _root_.Module.IsCohenMacaulay.mvPolynomial_of_isBaseChange {R : Type*} [CommRing R]
    [IsNoetherianRing R] {σ : Type*} [Finite σ]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] {N : Type*} [AddCommGroup N]
    [Module R N] [Module (MvPolynomial σ R) N] [IsScalarTower R (MvPolynomial σ R) N]
    {f : M →ₗ[R] N} (hf : IsBaseChange (MvPolynomial σ R) f) (hM : Module.IsCohenMacaulay R M) :
    Module.IsCohenMacaulay (MvPolynomial σ R) N := by
  obtain ⟨n, ⟨eσ⟩⟩ := Finite.exists_equiv_fin σ
  refine
    isCohenMacaulay_of_linearEquiv hf.equiv
      (isCohenMacaulay_tensor_of_algEquiv (MvPolynomial.renameEquiv R eσ.symm)
        (isCohenMacaulay_tensor_mvPolynomial_fin n hM))

end DCAG.CohenMacaulay.PolynomialBaseChange

end

namespace DCAG.CohenMacaulay.PolynomialAlgebra

open IsLocalRing RingTheory.Sequence
open DCAG.Flatness.RegularSequenceQuotient

/-- A commutative ring is a Cohen–Macaulay module over itself exactly when all of its
localizations at primes are Cohen–Macaulay local rings. -/
private lemma isCohenMacaulay_self_iff_forall_localization (R : Type*) [CommRing R] :
    Module.IsCohenMacaulay R R ↔
      ∀ (p : Ideal R) [p.IsPrime],
        Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  simp only [Module.IsCohenMacaulay, Module.support_self, Set.mem_univ, forall_const,
    Module.IsMaximalCohenMacaulay, ← Module.supportDim_self_eq_ringKrullDim]
  exact ⟨fun h p _ ↦ h ⟨p, ‹_›⟩, fun h p ↦ h p.asIdeal⟩

/-- **Stacks 00ND.** Let `R` be a Noetherian ring whose local rings are Cohen–Macaulay. Then the
local rings of a polynomial ring over `R` in finitely many variables are Cohen–Macaulay. -/
@[stacks 00ND, ega "IV 6.3.6", ega "IV 6.11.9"]
theorem _root_.Module.IsMaximalCohenMacaulay.of_isLocalization_atPrime_mvPolynomial
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    (hR :
      ∀ (p : Ideal R) [p.IsPrime],
        Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p))
    {σ : Type*} [Finite σ] (q : Ideal (MvPolynomial σ R)) [q.IsPrime] (S : Type*) [CommRing S]
    [Algebra (MvPolynomial σ R) S] [IsLocalization.AtPrime S q] [IsLocalRing S] :
    Module.IsMaximalCohenMacaulay S S :=
  have hP : Module.IsCohenMacaulay (MvPolynomial σ R) (MvPolynomial σ R) :=
    Module.IsCohenMacaulay.mvPolynomial_of_isBaseChange
      (IsBaseChange.linearMap R (MvPolynomial σ R))
      ((isCohenMacaulay_self_iff_forall_localization R).mpr hR)
  (Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv
        (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) S).toRingEquiv).mp
    ((isCohenMacaulay_self_iff_forall_localization _).mp hP q)

end DCAG.CohenMacaulay.PolynomialAlgebra
