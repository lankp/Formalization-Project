/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Spectrum/Prime/Constructible/GenericFinitePresentation/
ConstructibleImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; the proof.
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.Topology.Constructible.IrreducibleMeet
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.InvSubmonoid
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Images of constructible sets under maps of finite type

Let `R → S` be a ring map of finite type and `E ⊆ Spec S` a constructible set. The image of `E` in
`Spec R` contains an open dense subset of the closure of each of its points. For a map of finite
presentation the image is constructible, by Chevalley's theorem.

## Main results

* `image_constructible_contains_open_dense_in_closure`: the statement on images.
* `Algebra.FiniteType.exists_basicOpen_subset_range_comap`: if `S` is a domain that contains `R`,
  the image of `Spec S` contains a nonempty basic open set.

## References

* [Stacks Project, Tag 00FH](https://stacks.math.columbia.edu/tag/00FH)
-/

@[expose] public section

open Topology PrimeSpectrum

/-- If an open neighbourhood of `x` meets `closure {x}` only in `T`, then `T` contains an open dense
subset of `closure {x}`. -/
theorem exists_isOpen_dense_subset_closure_singleton_of_isOpen {X : Type*} [TopologicalSpace X]
    {x : X} {U T : Set X} (hU : IsOpen U) (hxU : x ∈ U) (hUT : U ∩ closure {x} ⊆ T) :
    ∃ D : Set (closure {x} : Set X), IsOpen D ∧ Dense D ∧ Subtype.val '' D ⊆ closure {x} ∩ T := by
  have := Subtype.preirreducibleSpace (isIrreducible_singleton (x := x)).closure.isPreirreducible
  have hD : IsOpen (Subtype.val ⁻¹' U : Set (closure {x} : Set X)) :=
    hU.preimage continuous_subtype_val
  refine ⟨_, hD, hD.dense (Set.nonempty_of_mem (x := ⟨x, isGenericPoint_closure.mem⟩)
    (Set.mem_preimage.2 hxU)), ?_⟩
  rw [Subtype.image_preimage_coe]
  exact Set.subset_inter Set.inter_subset_left ((Set.inter_comm _ _).subset.trans hUT)

/-! ### The image of the spectrum of a domain -/

/-- Let `T` be a finitely generated algebra over a domain `R` that contains `R`. The
elements of `T` become integral over a polynomial ring after multiplication by powers of one nonzero
polynomial. -/
private lemma exists_isIntegral_pow_smul {R T ι : Type*} [CommRing R] [IsDomain R] [CommRing T]
    [Algebra R T] [Algebra.FiniteType R T] [Algebra (MvPolynomial ι R) T]
    [IsScalarTower R (MvPolynomial ι R) T] [Algebra.IsAlgebraic (MvPolynomial ι R) T] :
    ∃ c : MvPolynomial ι R, c ≠ 0 ∧
      ∀ t : T, ∃ n : ℕ, IsIntegral (MvPolynomial ι R) (c ^ n • t) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := T)
  obtain ⟨c, hc, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples (MvPolynomial ι R) s
  refine ⟨c, hc, fun t ↦ ?_⟩
  have ht : t ∈ Algebra.adjoin R (s : Set T) := hs ▸ Algebra.mem_top
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, by simpa using h x hx⟩
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [IsScalarTower.algebraMap_apply R (MvPolynomial ι R) T, pow_zero, one_smul]
    exact isIntegral_algebraMap
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [smul_add, pow_add, mul_comm, mul_smul, mul_comm, mul_smul]
    exact (hm.smul _).add (hn.smul _)
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_smul_mul_comm]
    exact hm.mul hn

/-- Let `T` be an algebra over `P` whose elements become integral after multiplication by powers of
`c`, and let `Q` be an ideal of the integral closure of `P` in `T` that contains the image of an
ideal `q` of `P`. The elements of `q T` lie in `Q` after multiplication by powers of `c`. -/
private lemma exists_pow_smul_mem {P T : Type*} [CommRing P] [CommRing T] [Algebra P T] {c : P}
    (hc : ∀ t : T, ∃ n : ℕ, IsIntegral P (c ^ n • t)) {q : Ideal P}
    {Q : Ideal (integralClosure P T)} (hQ : ∀ y ∈ q, algebraMap P (integralClosure P T) y ∈ Q)
    {t : T} (ht : t ∈ q.map (algebraMap P T)) : ∃ n : ℕ, ∃ z ∈ Q, c ^ n • t = (z : T) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨y, hy, rfl⟩ := ht
    exact ⟨0, algebraMap P _ y, hQ y hy, by rw [pow_zero, one_smul]; rfl⟩
  | zero => exact ⟨0, 0, Q.zero_mem, by simp⟩
  | add t u _ _ ht hu =>
    obtain ⟨m, y, hy, hyt⟩ := ht
    obtain ⟨n, z, hz, hzu⟩ := hu
    refine ⟨m + n, c ^ n • y + c ^ m • z, Q.add_mem (Q.smul_of_tower_mem _ hy)
      (Q.smul_of_tower_mem _ hz), ?_⟩
    push_cast
    rw [← hyt, ← hzu, smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm n m]
  | smul a t _ ht =>
    obtain ⟨m, y, hy, hyt⟩ := ht
    obtain ⟨n, hn⟩ := hc a
    refine ⟨n + m, ⟨_, hn⟩ * y, Q.mul_mem_left _ hy, ?_⟩
    push_cast
    rw [← hyt, smul_eq_mul, pow_add, mul_smul_mul_comm]

/-- Let `T` be an algebra over `P` whose elements become integral after multiplication by powers of
`c`. Then every prime of `P` that does not contain `c` is the contraction of a prime of `T`. -/
private lemma mem_range_comap_of_notMem {P T : Type*} [CommRing P] [CommRing T] [IsDomain T]
    [Algebra P T] [FaithfulSMul P T] {c : P} (hc : ∀ t : T, ∃ n : ℕ, IsIntegral P (c ^ n • t))
    (q : PrimeSpectrum P) (hq : c ∉ q.asIdeal) : q ∈ Set.range (comap (algebraMap P T)) := by
  rw [mem_range_comap_iff]
  refine le_antisymm (fun x hx ↦ ?_) Ideal.le_comap_map
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := integralClosure P T) q.asIdeal (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp fun _ _ h ↦
        FaithfulSMul.algebraMap_injective P T (congrArg Subtype.val h)]
      exact bot_le)
  replace hQq (y : P) : algebraMap P (integralClosure P T) y ∈ Q ↔ y ∈ q.asIdeal := by
    rw [← hQq]; rfl
  obtain ⟨n, z, hz, h⟩ := exists_pow_smul_mem hc (fun y ↦ (hQq y).mpr) hx
  have hz' : z = algebraMap P _ (c ^ n * x) :=
    Subtype.ext (by rw [← h, Algebra.smul_def, ← map_mul]; rfl)
  rw [hz', hQq] at hz
  exact (q.isPrime.mem_or_mem hz).resolve_left fun h ↦ hq (q.isPrime.mem_of_pow_mem _ h)

/-- Let `T` be a finitely generated algebra over `R` that contains `R` and is a domain. Then the
image of `Spec T` in `Spec R` contains a nonempty basic open set. -/
theorem Algebra.FiniteType.exists_basicOpen_subset_range_comap (R T : Type*) [CommRing R]
    [CommRing T] [IsDomain T] [Algebra R T] [FaithfulSMul R T] [Algebra.FiniteType R T] :
    ∃ f : R, f ≠ 0 ∧
      (basicOpen f : Set (PrimeSpectrum R)) ⊆ Set.range (comap (algebraMap R T)) := by
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R T).isDomain
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' R T
  let : Algebra (MvPolynomial ι R) T := (MvPolynomial.aeval y).toAlgebra
  have : IsScalarTower R (MvPolynomial ι R) T := .of_algebraMap_eq fun r ↦ by
    exact (MvPolynomial.aeval_C y r).symm
  have : FaithfulSMul (MvPolynomial ι R) T := (faithfulSMul_iff_algebraMap_injective _ _).mpr hy.1
  have : Algebra.IsAlgebraic (MvPolynomial ι R) T :=
    have := hy.isAlgebraic
    .of_ringHom_of_comp_eq (hy.1.aevalEquiv : MvPolynomial ι R →+* Algebra.adjoin R (Set.range y))
      (RingHom.id T) hy.1.aevalEquiv.surjective Function.injective_id
      (RingHom.ext fun x ↦ hy.1.algebraMap_aevalEquiv x)
  obtain ⟨c, hc, h⟩ := exists_isIntegral_pow_smul (R := R) (T := T) (ι := ι)
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hc
  refine ⟨c.coeff m, hm, fun p hp ↦ ?_⟩
  let g : MvPolynomial ι R →+* MvPolynomial ι (R ⧸ p.asIdeal) :=
    MvPolynomial.map (Ideal.Quotient.mk p.asIdeal)
  obtain ⟨t, ht⟩ := mem_range_comap_of_notMem h ⟨RingHom.ker g, RingHom.ker_isPrime g⟩ fun hc ↦ by
    have := congrArg (·.coeff m) (RingHom.mem_ker.mp hc)
    simp only [g, MvPolynomial.coeff_map] at this
    exact hp (Ideal.Quotient.eq_zero_iff_mem.mp this)
  refine ⟨t, ?_⟩
  rw [IsScalarTower.algebraMap_eq R (MvPolynomial ι R) T, comap_comp_apply, ht]
  ext x
  simp [g, MvPolynomial.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]

/-! ### The image of a constructible set -/

/-- The primes of the localization of `S ⧸ η` at `b` contract to primes of `S` in `D(b) ∩ V(η)`. -/
private lemma comap_mem_basicOpen_inter_zeroLocus {S : Type*} [CommRing S] (η : PrimeSpectrum S)
    (b : S) (t : PrimeSpectrum (Localization.Away (Ideal.Quotient.mk η.asIdeal b))) :
    comap ((algebraMap (S ⧸ η.asIdeal) _).comp (Ideal.Quotient.mk η.asIdeal)) t ∈
      (basicOpen b ∩ zeroLocus η.asIdeal : Set (PrimeSpectrum S)) := by
  refine ⟨fun h ↦ t.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
    (IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk η.asIdeal b))), fun x hx ↦ ?_⟩
  change algebraMap _ _ (Ideal.Quotient.mk η.asIdeal x) ∈ t.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  exact t.asIdeal.zero_mem

/-- Let `φ : R → S` be a ring map of finite type, `η` a prime of `S`, and `b` an element of `S`
outside `η`. For some `f` outside `φ⁻¹(η)`, every prime in `D(f) ∩ V(φ⁻¹(η))` is the contraction of
a prime in `D(b) ∩ V(η)`. -/
private lemma exists_basicOpen_inter_zeroLocus_subset {R S : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : φ.FiniteType) (η : PrimeSpectrum S) {b : S} (hb : b ∉ η.asIdeal) :
    ∃ f ∉ (comap φ η).asIdeal,
      (basicOpen f : Set (PrimeSpectrum R)) ∩ zeroLocus (comap φ η).asIdeal ⊆
        comap φ '' (basicOpen b ∩ zeroLocus η.asIdeal) := by
  let p := η.asIdeal.comap φ
  let T := Localization.Away (Ideal.Quotient.mk η.asIdeal b)
  let θ : S →+* T := (algebraMap (S ⧸ η.asIdeal) T).comp (Ideal.Quotient.mk η.asIdeal)
  let ψ : R ⧸ p →+* T := (algebraMap (S ⧸ η.asIdeal) T).comp (Ideal.quotientMap η.asIdeal φ le_rfl)
  have hψ : ψ.comp (Ideal.Quotient.mk p) = θ.comp φ := RingHom.ext fun x ↦ rfl
  have hb : Submonoid.powers (Ideal.Quotient.mk η.asIdeal b) ≤ nonZeroDivisors _ :=
    Submonoid.powers_le.mpr <| mem_nonZeroDivisors_of_ne_zero <|
      Ideal.Quotient.eq_zero_iff_mem.not.mpr hb
  have : IsDomain T := IsLocalization.isDomain_localization hb
  have hθ : θ.FiniteType := (RingHom.finiteType_algebraMap.mpr inferInstance).comp
    (.of_surjective _ Ideal.Quotient.mk_surjective)
  let := ψ.toAlgebra
  have : Algebra.FiniteType (R ⧸ p) T :=
    RingHom.FiniteType.of_comp_finiteType (f := Ideal.Quotient.mk p) (hψ ▸ hθ.comp hφ)
  have : FaithfulSMul (R ⧸ p) T := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((IsLocalization.injective T hb).comp (Ideal.quotientMap_injective' (H := le_rfl) le_rfl) :
      Function.Injective ψ)
  obtain ⟨f, hf, hfT⟩ := Algebra.FiniteType.exists_basicOpen_subset_range_comap (R ⧸ p) T
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  refine ⟨f, Ideal.Quotient.eq_zero_iff_mem.not.mp hf, fun q ⟨hfq, hq⟩ ↦ ?_⟩
  obtain ⟨q, rfl⟩ : q ∈ Set.range (comap (Ideal.Quotient.mk p)) := by
    rwa [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  obtain ⟨t, rfl⟩ := hfT hfq
  exact ⟨comap θ t, comap_mem_basicOpen_inter_zeroLocus η b t, (congrArg (comap · t) hψ).symm⟩

/-- Let `φ : R → S` be a ring map of finite type, `E ⊆ Spec S` a constructible subset, and `ξ` a
point of its image in `Spec R`. Then the intersection of the image with `closure {ξ}` contains an
open dense subset of `closure {ξ}`. -/
@[stacks 00FH]
theorem image_constructible_contains_open_dense_in_closure
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : φ.FiniteType)
    (E : Set (PrimeSpectrum S)) (hE : Topology.IsConstructible E)
    (ξ : PrimeSpectrum R) (hξ : ξ ∈ PrimeSpectrum.comap φ '' E) :
    ∃ D : Set (closure {ξ} : Set (PrimeSpectrum R)),
      IsOpen D ∧ Dense D ∧ (Subtype.val '' D) ⊆ closure {ξ} ∩ (PrimeSpectrum.comap φ '' E) := by
  obtain ⟨η, hη, rfl⟩ := hξ
  obtain ⟨U, hU, hηU, hUE⟩ := hE.exists_isOpen_inter_closure_singleton_subset hη
  obtain ⟨_, ⟨b, rfl⟩, hηb, hbU⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open hηU hU
  obtain ⟨f, hf, h⟩ := exists_basicOpen_inter_zeroLocus_subset hφ η hηb
  refine exists_isOpen_dense_subset_closure_singleton_of_isOpen (basicOpen f).isOpen hf ?_
  rw [PrimeSpectrum.closure_singleton] at hUE ⊢
  exact h.trans (Set.image_mono fun _ hx ↦ hUE ⟨hbU hx.1, hx.2⟩)
