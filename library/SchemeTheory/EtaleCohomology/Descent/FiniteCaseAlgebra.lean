/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/FiniteCaseAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.Unramified.Locus
public import Mathlib.Tactic.Polynomial.Basic
public import Preliminaries.CommutativeAlgebra.Etale.LocalStructure
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent

/-!
# Idempotents and étale localization of finite algebras

## Main results

* `DCAG.EtaleCohomology.exists_etale_completeOrthogonalIdempotents_tensorBaseChange`: the étale
  local structure of a finite algebra and an étale algebra over it.
* `DCAG.EtaleCohomology.exists_notMem_forall_dvd_completeOrthogonalIdempotents_liesOver`: after a
  localization of the base only the idempotents with a prime over the given one remain.
* `DCAG.EtaleCohomology.isPurelyInseparable_residueField_of_surjectiveOnStalks`: purely inseparable
  residue fields.

## References

* [Stacks Project, Tag 00UL](https://stacks.math.columbia.edu/tag/00UL)
* [Stacks Project, Tag 04DQ](https://stacks.math.columbia.edu/tag/04DQ)
-/

@[expose] public section

universe u v w

namespace DCAG.EtaleCohomology

/-- Let `K ⊆ F ⊆ E` be fields. If `E` is separable over `F` and purely inseparable over `K`, then `E
= F`. -/
theorem bijective_algebraMap_of_isSeparable_of_isPurelyInseparable
    (K : Type u) (F : Type v) (E : Type w) [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    [Algebra.IsSeparable F E] [IsPurelyInseparable K E] :
    Function.Bijective (algebraMap F E) :=
  have := IsPurelyInseparable.tower_top K F E
  IsPurelyInseparable.bijective_algebraMap_of_isSeparable F E

variable {A : Type u} {R : Type v} {S : Type w} [CommRing A] [CommRing R] [CommRing S]

section ResidueField

variable [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
  (p : Ideal A) [p.IsPrime] (t : Ideal R) [t.IsPrime] [t.LiesOver p]
  (s : Ideal S) [s.IsPrime] [s.LiesOver t] [s.LiesOver p]
  [Algebra (Localization.AtPrime p) (Localization.AtPrime t)]
  [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime t)]
  [Algebra (Localization.AtPrime t) (Localization.AtPrime s)]
  [IsScalarTower R (Localization.AtPrime t) (Localization.AtPrime s)]
  [Algebra (Localization.AtPrime p) (Localization.AtPrime s)]
  [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime s)]

/-- Let `s` be a prime of `S` over the primes `t` of `R` and `p` of `A`. If `S` is unramified over
`R` at `s` and `κ(s)` is purely inseparable over `κ(p)`, then `κ(s) = κ(t)`. -/
theorem bijective_algebraMap_residueField_of_isPurelyInseparable
    [Algebra.EssFiniteType R S] [Algebra.IsUnramifiedAt R s]
    (h : IsPurelyInseparable p.ResidueField s.ResidueField) :
    Function.Bijective (algebraMap t.ResidueField s.ResidueField) :=
  bijective_algebraMap_of_isSeparable_of_isPurelyInseparable
    p.ResidueField t.ResidueField s.ResidueField

end ResidueField

/-- If an integral `A`-algebra has no prime over `p`, then some `a ∉ p` is zero in it. -/
theorem exists_notMem_algebraMap_eq_zero_of_forall_not_liesOver
    {T : Type w} [CommRing T] [Algebra A T] [Algebra.IsIntegral A T]
    (p : Ideal A) [p.IsPrime] (h : ∀ q : Ideal T, q.IsPrime → ¬ q.LiesOver p) :
    ∃ a ∉ p, algebraMap A T a = 0 := by
  by_cases hker : RingHom.ker (algebraMap A T) ≤ p
  · obtain ⟨Q, -, hQ, hQ'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal T)
      (by simpa [← RingHom.ker_eq_comap_bot] using hker)
    exact absurd ((Ideal.liesOver_iff Q p).mpr hQ'.symm) (h Q hQ)
  · obtain ⟨a, ha, hap⟩ := IsConcreteLE.not_le_iff_exists.mp hker
    exact ⟨a, hap, ha⟩

/-- The isomorphism `R × S ≅ S × R` of algebras. -/
def prodCommAlgEquiv (A R S : Type*) [CommSemiring A] [Semiring R] [Semiring S]
    [Algebra A R] [Algebra A S] : (R × S) ≃ₐ[A] (S × R) :=
  { RingEquiv.prodComm with commutes' := fun _ ↦ rfl }

/-- Quasi-finiteness at equal primes. -/
theorem quasiFiniteAt_congr [Algebra A R] {q q' : Ideal R} [q.IsPrime] [q'.IsPrime] (h : q = q')
    (H : Algebra.QuasiFiniteAt A q) : Algebra.QuasiFiniteAt A q' := by
  cases h
  exact H

section Prod

variable [Algebra A R] [Algebra A S]

/-- If `R` is quasi-finite at `q`, then so is `R × S` at `q × S`. -/
theorem quasiFiniteAt_prod_top (q : Ideal R) [q.IsPrime] [Algebra.QuasiFiniteAt A q]
    [(q.prod (⊤ : Ideal S)).IsPrime] :
    Algebra.QuasiFiniteAt A (q.prod (⊤ : Ideal S)) := by
  let : Algebra (R × S) (Localization.AtPrime q) :=
    ((algebraMap R (Localization.AtPrime q)).comp (RingHom.fst R S)).toAlgebra
  have hmap : ∀ x : R × S, algebraMap (R × S) (Localization.AtPrime q) x =
      algebraMap R (Localization.AtPrime q) x.1 := fun _ ↦ rfl
  have hcompl : ∀ s : R × S,
      s ∈ (q.prod (⊤ : Ideal S)).primeCompl ↔ s.1 ∈ q.primeCompl := by
    simp [Ideal.primeCompl]
  have : IsLocalization (q.prod (⊤ : Ideal S)).primeCompl (Localization.AtPrime q) := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [hmap]
      exact IsLocalization.map_units (M := q.primeCompl) _
        ⟨(s : R × S).1, (hcompl (s : R × S)).mp s.2⟩
    · intro z
      obtain ⟨⟨x, s⟩, hs⟩ := IsLocalization.surj (M := q.primeCompl) z
      refine ⟨⟨(x, 0), ⟨((s : R), (1 : S)), (hcompl ((s : R), (1 : S))).mpr s.2⟩⟩, ?_⟩
      rw [hmap, hmap]
      exact hs
    · intro x y h
      rw [hmap, hmap] at h
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).mp h
      exact ⟨⟨((c : R), (0 : S)), (hcompl ((c : R), (0 : S))).mpr c.2⟩, Prod.ext hc (by simp)⟩
  let : IsScalarTower A (R × S) (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ by
      rw [hmap]
      exact IsScalarTower.algebraMap_apply A R (Localization.AtPrime q) a
  exact (Algebra.QuasiFinite.iff_of_algEquiv
    ((IsLocalization.algEquiv (q.prod (⊤ : Ideal S)).primeCompl
      (Localization.AtPrime (q.prod (⊤ : Ideal S)))
      (Localization.AtPrime q)).restrictScalars A)).mpr inferInstance

/-- If `S` is quasi-finite at `q`, then so is `R × S` at `R × q`. -/
theorem quasiFiniteAt_top_prod (q : Ideal S) [q.IsPrime]
    [Algebra.QuasiFiniteAt A q] [((⊤ : Ideal R).prod q).IsPrime] :
    Algebra.QuasiFiniteAt A ((⊤ : Ideal R).prod q) := by
  have hp : (q.prod (⊤ : Ideal R)).IsPrime := Ideal.isPrime_ideal_prod_top
  have h₁ : Algebra.QuasiFiniteAt A (q.prod (⊤ : Ideal R)) := quasiFiniteAt_prod_top q
  have hswap : (q.prod (⊤ : Ideal R)).comap (prodCommAlgEquiv A R S).toRingHom =
      (⊤ : Ideal R).prod q := by
    ext x
    simp [Ideal.mem_prod, prodCommAlgEquiv, RingEquiv.prodComm]
  exact quasiFiniteAt_congr hswap
    (Algebra.QuasiFiniteAt.comap_algEquiv _ (prodCommAlgEquiv A R S))

end Prod

/-- Let `b` be an idempotent of an integral `A`-algebra that lies in every prime over `p`. Then `b ·
a = 0` for some `a ∉ p`. -/
theorem exists_notMem_mul_algebraMap_eq_zero_of_forall_mem [Algebra A R]
    [Algebra.IsIntegral A R] (p : Ideal A) [p.IsPrime] {b : R} (hb : IsIdempotentElem b)
    (h : ∀ q : Ideal R, q.IsPrime → q.LiesOver p → b ∈ q) :
    ∃ a ∉ p, b * algebraMap A R a = 0 := by
  have hnone : ∀ Q : Ideal (R ⧸ Ideal.span {(1 : R) - b}), Q.IsPrime → ¬ Q.LiesOver p := by
    intro Q hQ hQp
    have hqp : (Q.comap (Ideal.Quotient.mk (Ideal.span {(1 : R) - b}))).IsPrime := hQ.comap _
    have : (Q.comap (Ideal.Quotient.mk (Ideal.span {(1 : R) - b}))).LiesOver p := by
      refine ⟨hQp.over.trans (Ideal.ext fun c ↦ ?_)⟩
      simp [Ideal.under, Ideal.mem_comap]
    have hb' : b ∈ Q.comap (Ideal.Quotient.mk (Ideal.span {(1 : R) - b})) :=
      h _ hqp inferInstance
    have h1b : (1 : R) - b ∈ Q.comap (Ideal.Quotient.mk (Ideal.span {(1 : R) - b})) := by
      refine Ideal.mem_comap.mpr ?_
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
      exact Q.zero_mem
    exact hqp.ne_top ((Ideal.eq_top_iff_one _).mpr (by
      simpa using (Q.comap (Ideal.Quotient.mk (Ideal.span {(1 : R) - b}))).add_mem h1b hb'))
  obtain ⟨a, hap, ha⟩ := exists_notMem_algebraMap_eq_zero_of_forall_not_liesOver
    (T := R ⧸ Ideal.span {(1 : R) - b}) p hnone
  refine ⟨a, hap, ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha)
  rw [← hr, show b * (r * ((1 : R) - b)) = r * (b - b * b) by ring, hb.eq]
  simp

variable [Algebra R S]

/-- If `Spec S ⟶ Spec R` has open image and a prime of `S` lies over `t`, then the image contains
`D(a)` for some `a ∉ t`. -/
theorem exists_notMem_basicOpen_subset_range_comap
    {t : Ideal R} [t.IsPrime] {s : Ideal S} [s.IsPrime] [s.LiesOver t]
    (h : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R S)))) :
    ∃ a ∉ t, (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
  have hmem : (⟨t, ‹t.IsPrime›⟩ : PrimeSpectrum R) ∈
      Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
    refine ⟨⟨s, ‹s.IsPrime›⟩, ?_⟩
    ext : 1
    exact (s.over_def t).symm
  obtain ⟨-, ⟨a, rfl⟩, ha, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hmem h
  exact ⟨a, ha, hsub⟩

section LocalStructureTransport

open TensorProduct

/-- Two homomorphisms from `κ(I)` to a field are equal if they agree on `R`. -/
theorem ringHom_ext_residueField {R F : Type*} [CommRing R] [Field F] (I : Ideal R) [I.IsPrime]
    {φ ψ : I.ResidueField →+* F}
    (h : ∀ x : R, φ (algebraMap R I.ResidueField x) = ψ (algebraMap R I.ResidueField x)) :
    φ = ψ := by
  refine IsLocalization.ringHom_ext (M := nonZeroDivisors (R ⧸ I)) (RingHom.ext fun x ↦ ?_)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  simpa [Ideal.algebraMap_quotient_residueField_mk] using h y

/-- The preimage under a homomorphism of `A`-algebras of a prime over `p` lies over `p`. -/
theorem liesOver_comap {A R S : Type*} [CommRing A] [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] (f : R →ₐ[A] S) (p : Ideal A) (q : Ideal S) [q.LiesOver p] :
    (q.comap f.toRingHom).LiesOver p := by
  refine ⟨?_⟩
  rw [Ideal.under_def, Ideal.comap_comap]
  change p = Ideal.comap ((f : R →+* S).comp (algebraMap A R)) q
  rw [AlgHom.comp_algebraMap]
  exact q.over_def p

/-- Let `f : R ⟶ S` be a surjection of `A`-algebras and `f x` an idempotent. If `R[1/x]` is finite
over `A`, then so is `S[1/f x]`. -/
theorem moduleFinite_away_of_surjective
    {A R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (f : R →ₐ[A] S) (hf : Function.Surjective f) (x : R) {y : S} (hxy : f x = y)
    (hy : IsIdempotentElem y) [Module.Finite A (Localization.Away x)] :
    Module.Finite A (Localization.Away y) := by
  have hone : algebraMap S (Localization.Away y) y = 1 :=
    IsLocalization.Away.algebraMap_eq_one_of_isIdempotentElem hy
  let F : R →ₐ[A] Localization.Away y := (IsScalarTower.toAlgHom A S _).comp f
  have hF : ∀ r, F r = algebraMap S (Localization.Away y) (f r) := fun _ ↦ rfl
  have hunit : ∀ z : Submonoid.powers x, IsUnit (F z) := by
    rintro ⟨-, n, rfl⟩
    rw [hF, map_pow, map_pow, hxy, hone, one_pow]
    exact isUnit_one
  let g : Localization.Away x →ₐ[A] Localization.Away y := IsLocalization.liftAlgHom hunit
  refine Module.Finite.of_surjective g.toLinearMap fun z ↦ ?_
  obtain ⟨s, rfl⟩ := IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem
    (S := Localization.Away y) y hy z
  obtain ⟨r, rfl⟩ := hf s
  exact ⟨algebraMap R _ r, IsLocalization.lift_eq hunit r⟩

/-- Let `f : R ⟶ S` be a homomorphism of `A`-algebras that is surjective on local rings, and let
`q₂` be a prime of `S` over `p`. If `κ(f⁻¹(q₂))` is purely inseparable over `κ(p)`, then so is
`κ(q₂)`. -/
theorem isPurelyInseparable_residueField_of_surjectiveOnStalks
    {A R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (p : Ideal A) [p.IsPrime] (f : R →ₐ[A] S) (hf : (f : R →+* S).SurjectiveOnStalks)
    (q₁ : Ideal R) [q₁.IsPrime] [q₁.LiesOver p]
    (q₂ : Ideal S) [q₂.IsPrime] [q₂.LiesOver p]
    (hq : q₁ = q₂.comap f.toRingHom)
    (h : letI := Localization.AtPrime.algebraOfLiesOver p q₁
      IsPurelyInseparable p.ResidueField q₁.ResidueField) :
    letI := Localization.AtPrime.algebraOfLiesOver p q₂
    IsPurelyInseparable p.ResidueField q₂.ResidueField := by
  let := Localization.AtPrime.algebraOfLiesOver p q₁
  let := Localization.AtPrime.algebraOfLiesOver p q₂
  have hbij : Function.Bijective (Ideal.ResidueField.map q₁ q₂ f.toRingHom hq) :=
    hf.residueFieldMap_bijective q₁ q₂ hq
  have key : (Ideal.ResidueField.map q₁ q₂ f.toRingHom hq).comp
      (algebraMap p.ResidueField q₁.ResidueField) =
      algebraMap p.ResidueField q₂.ResidueField := by
    refine ringHom_ext_residueField p fun x ↦ ?_
    simp only [RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply A p.ResidueField q₁.ResidueField,
      ← IsScalarTower.algebraMap_apply A p.ResidueField q₂.ResidueField,
      IsScalarTower.algebraMap_apply A R q₁.ResidueField,
      IsScalarTower.algebraMap_apply A S q₂.ResidueField,
      Ideal.ResidueField.map_algebraMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.commutes]
  exact AlgEquiv.isPurelyInseparable
    ({ RingEquiv.ofBijective _ hbij with
        commutes' := fun x ↦ RingHom.congr_fun key x } :
      q₁.ResidueField ≃ₐ[p.ResidueField] q₂.ResidueField)

/-- `isPurelyInseparable_residueField_of_surjectiveOnStalks` for a surjection. -/
theorem isPurelyInseparable_residueField_of_surjective
    {A R S : Type*} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    (p : Ideal A) [p.IsPrime] (f : R →ₐ[A] S) (hf : Function.Surjective f)
    (q₁ : Ideal R) [q₁.IsPrime] [q₁.LiesOver p]
    (q₂ : Ideal S) [q₂.IsPrime] [q₂.LiesOver p]
    (hq : q₁ = q₂.comap f.toRingHom)
    (h : letI := Localization.AtPrime.algebraOfLiesOver p q₁
      IsPurelyInseparable p.ResidueField q₁.ResidueField) :
    letI := Localization.AtPrime.algebraOfLiesOver p q₂
    IsPurelyInseparable p.ResidueField q₂.ResidueField :=
  isPurelyInseparable_residueField_of_surjectiveOnStalks p f
    (RingHom.surjectiveOnStalks_of_surjective hf) q₁ q₂ hq h

/-- Let `e 0, …, e n` be idempotents of an `A'`-algebra `T` such that, for `i < n`, `T[1/e i]` is
finite over `A'` with one prime over `p'`, whose residue field is purely inseparable over `κ(p')`,
and `T[1/e n]` is quasi-finite at no prime over `p'`. Their images in a quotient `D` have these
properties, with at most one prime over `p'`. -/
theorem localStructure_image_of_surjective
    {A' T D : Type*} [CommRing A'] [CommRing T] [CommRing D] [Algebra A' T] [Algebra A' D]
    (p' : Ideal A') [p'.IsPrime] {n : ℕ} (e : Fin (n + 1) → T)
    (hidem : ∀ i, IsIdempotentElem (e i))
    (r : Fin n → Ideal T) (hrp : ∀ i, (r i).IsPrime) (hro : ∀ i, (r i).LiesOver p')
    (hfin : ∀ i : Fin n, Module.Finite A' (Localization.Away (e i.castSucc)))
    (huniq : ∀ (i : Fin n) (q : Ideal T), q.IsPrime → q.LiesOver p' → e i.castSucc ∉ q → q = r i)
    (hres : ∀ i : Fin n, letI := Localization.AtPrime.algebraOfLiesOver p' (r i)
      IsPurelyInseparable p'.ResidueField (r i).ResidueField)
    (hlast : ∀ q : Ideal T, ∀ _ : q.IsPrime, q.LiesOver p' → e (Fin.last n) ∉ q →
      ¬ Algebra.QuasiFiniteAt A' q)
    (π : T →ₐ[A'] D) (hπ : Function.Surjective π)
    (hqf : ∀ q : Ideal D, ∀ _ : q.IsPrime, Algebra.QuasiFiniteAt A' q →
      Algebra.QuasiFiniteAt A' (q.comap π.toRingHom)) :
    (∀ i : Fin n, Module.Finite A' (Localization.Away (π (e i.castSucc)))) ∧
    (∀ (i : Fin n) (q₁ q₂ : Ideal D), ∀ _ : q₁.IsPrime, ∀ _ : q₂.IsPrime,
      q₁.LiesOver p' → q₂.LiesOver p' →
      π (e i.castSucc) ∉ q₁ → π (e i.castSucc) ∉ q₂ → q₁ = q₂) ∧
    (∀ (i : Fin n) (q : Ideal D), ∀ _ : q.IsPrime, ∀ _ : q.LiesOver p', π (e i.castSucc) ∉ q →
      letI := Localization.AtPrime.algebraOfLiesOver p' q
      IsPurelyInseparable p'.ResidueField q.ResidueField) ∧
    (∀ q : Ideal D, ∀ _ : q.IsPrime, q.LiesOver p' → π (e (Fin.last n)) ∉ q →
      ¬ Algebra.QuasiFiniteAt A' q) := by
  refine ⟨fun i ↦ ?_, fun i q₁ q₂ h₁ h₂ ho₁ ho₂ hn₁ hn₂ ↦ ?_, fun i q hq hqo hn ↦ ?_,
    fun q hq hqo hn hqfa ↦ ?_⟩
  · have := hfin i
    exact moduleFinite_away_of_surjective π hπ (e i.castSucc) rfl ((hidem _).map π.toRingHom)
  · have k₁ : q₁.comap π.toRingHom = r i :=
      huniq i _ inferInstance (liesOver_comap π p' q₁) (by simpa using hn₁)
    have k₂ : q₂.comap π.toRingHom = r i :=
      huniq i _ inferInstance (liesOver_comap π p' q₂) (by simpa using hn₂)
    exact Ideal.comap_injective_of_surjective (π : T →+* D) hπ (k₁.trans k₂.symm)
  · have := hrp i
    have := hro i
    have hri : r i = q.comap π.toRingHom :=
      (huniq i _ inferInstance (liesOver_comap π p' q) (by simpa using hn)).symm
    exact isPurelyInseparable_residueField_of_surjective p' π hπ (r i) q hri (hres i)
  · exact hlast (q.comap π.toRingHom) inferInstance (liesOver_comap π p' q)
      (by simpa using hn) (hqf q hq hqfa)

/-- If `T = X × Y` and `X` is quasi-finite at `q`, then `T` is quasi-finite at the preimage of `q`.
-/
private theorem quasiFiniteAt_comap_fst_comp {A' T X Y : Type*} [CommRing A'] [CommRing T]
    [CommRing X] [CommRing Y] [Algebra A' T] [Algebra A' X] [Algebra A' Y] (ι : T ≃ₐ[A'] X × Y)
    (q : Ideal X) [q.IsPrime] [Algebra.QuasiFiniteAt A' q] :
    Algebra.QuasiFiniteAt A' (q.comap ((AlgHom.fst A' X Y).comp ι.toAlgHom).toRingHom) := by
  have : (q.prod (⊤ : Ideal Y)).IsPrime := Ideal.isPrime_ideal_prod_top
  have : Algebra.QuasiFiniteAt A' (q.prod (⊤ : Ideal Y)) := quasiFiniteAt_prod_top q
  have h : q.comap ((AlgHom.fst A' X Y).comp ι.toAlgHom).toRingHom =
      (q.prod (⊤ : Ideal Y)).comap ι.toRingHom := by
    ext x
    simp [Ideal.mem_comap]
  exact quasiFiniteAt_congr h.symm (Algebra.QuasiFiniteAt.comap_algEquiv _ ι)

/-- If `T = X × Y` and `Y` is quasi-finite at `q`, then `T` is quasi-finite at the preimage of `q`.
-/
private theorem quasiFiniteAt_comap_snd_comp {A' T X Y : Type*} [CommRing A'] [CommRing T]
    [CommRing X] [CommRing Y] [Algebra A' T] [Algebra A' X] [Algebra A' Y] (ι : T ≃ₐ[A'] X × Y)
    (q : Ideal Y) [q.IsPrime] [Algebra.QuasiFiniteAt A' q] :
    Algebra.QuasiFiniteAt A' (q.comap ((AlgHom.snd A' X Y).comp ι.toAlgHom).toRingHom) := by
  have : ((⊤ : Ideal X).prod q).IsPrime := Ideal.isPrime_ideal_prod_top'
  have : Algebra.QuasiFiniteAt A' ((⊤ : Ideal X).prod q) := quasiFiniteAt_top_prod q
  have h : q.comap ((AlgHom.snd A' X Y).comp ι.toAlgHom).toRingHom =
      ((⊤ : Ideal X).prod q).comap ι.toRingHom := by
    ext x
    simp [Ideal.mem_comap]
  exact quasiFiniteAt_congr h.symm (Algebra.QuasiFiniteAt.comap_algEquiv _ ι)

end LocalStructureTransport

section Shrinking

/-- If `y · x = 0`, then `y = 0` in the localization at `x`. -/
theorem algebraMap_eq_zero_of_mul_eq_zero {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    (x : R) [IsLocalization.Away x T] {y : R} (h : y * x = 0) : algebraMap R T y = 0 := by
  have hu : IsUnit (algebraMap R T x) := IsLocalization.Away.algebraMap_isUnit x
  refine hu.mul_left_eq_zero.mp ?_
  rw [← map_mul, h, map_zero]

/-- Let `Q i` be finitely many properties of elements of `A`, each true for all multiples of some
element outside the prime `p`. Then all are true for the multiples of one element outside `p`. -/
theorem exists_notMem_forall_dvd_of_forall_exists {A : Type*} [CommRing A] (p : Ideal A)
    [p.IsPrime] {ι : Type*} [Finite ι] (Q : ι → A → Prop)
    (h : ∀ i, ∃ a ∉ p, ∀ a' : A, a ∣ a' → Q i a') :
    ∃ a ∉ p, ∀ a' : A, a ∣ a' → ∀ i, Q i a' := by
  classical
  cases nonempty_fintype ι
  choose a hap ha using h
  refine ⟨∏ i, a i, Submonoid.prod_mem p.primeCompl fun i _ ↦ hap i, fun a' hdvd i ↦ ?_⟩
  exact ha i a' ((Finset.dvd_prod_of_mem a (Finset.mem_univ i)).trans hdvd)

/-- Let `b i` be finitely many idempotents of an integral `A`-algebra that lie in every prime over
`p`. Then some `a ∉ p` and its multiples annihilate all `b i`. -/
theorem exists_notMem_forall_dvd_forall_mul_algebraMap_eq_zero
    {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] [Algebra.IsIntegral A R]
    (p : Ideal A) [p.IsPrime] {ι : Type*} [Finite ι] (b : ι → R)
    (hb : ∀ i, IsIdempotentElem (b i))
    (h : ∀ (i : ι) (q : Ideal R), q.IsPrime → q.LiesOver p → b i ∈ q) :
    ∃ a ∉ p, ∀ a' : A, a ∣ a' → ∀ i, b i * algebraMap A R a' = 0 := by
  refine exists_notMem_forall_dvd_of_forall_exists p
    (fun i a ↦ b i * algebraMap A R a = 0) fun i ↦ ?_
  obtain ⟨a, hap, ha⟩ := exists_notMem_mul_algebraMap_eq_zero_of_forall_mem p (hb i) (h i)
  refine ⟨a, hap, fun a' hdvd ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hdvd
  rw [map_mul, ← mul_assoc, ha, zero_mul]

/-- A complete family of orthogonal idempotents stays complete without members that are zero. -/
theorem completeOrthogonalIdempotents_comp_of_eq_zero
    {R : Type*} [CommRing R] {I J : Type*} [Fintype I] [Fintype J]
    {e : I → R} (he : CompleteOrthogonalIdempotents e) (f : J ↪ I)
    (h : ∀ i, i ∉ Set.range f → e i = 0) :
    CompleteOrthogonalIdempotents (e ∘ f) := by
  classical
  refine ⟨he.1.embedding f, ?_⟩
  have h₁ : ∑ i ∈ Finset.univ.image f, e i = ∑ i : I, e i :=
    Finset.sum_subset (Finset.subset_univ _)
      fun i _ hi ↦ h i (by simpa [Finset.mem_image, Set.mem_range] using hi)
  have h₂ : ∑ j : J, (e ∘ f) j = ∑ i ∈ Finset.univ.image f, e i :=
    (Finset.sum_image fun x _ y _ hxy ↦ f.injective hxy).symm
  exact h₂.trans (h₁.trans he.complete)

/-- Let `e i` be complete orthogonal idempotents of an integral `A`-algebra `R`, and let those
outside the image of `f` lie in every prime over `p`. Then the `e (f j)` are complete in `R[1/a]`
for some `a ∉ p` and its multiples. -/
theorem exists_notMem_forall_dvd_completeOrthogonalIdempotents_comp
    {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] [Algebra.IsIntegral A R]
    (p : Ideal A) [p.IsPrime] {n : ℕ} {e : Fin n → R} (he : CompleteOrthogonalIdempotents e)
    {J : Type*} [Fintype J] (f : J ↪ Fin n)
    (hout : ∀ i, i ∉ Set.range f → ∀ q : Ideal R, q.IsPrime → q.LiesOver p → e i ∈ q) :
    ∃ a ∉ p, ∀ a' : A, a ∣ a' → CompleteOrthogonalIdempotents
      (fun j : J ↦ algebraMap R (Localization.Away (algebraMap A R a')) (e (f j))) := by
  classical
  obtain ⟨a, hap, ha⟩ := exists_notMem_forall_dvd_forall_mul_algebraMap_eq_zero p
    (ι := {i : Fin n // i ∉ Set.range f}) (fun i ↦ e i.1) (fun i ↦ he.idem i.1)
    (fun i ↦ hout i.1 i.2)
  refine ⟨a, hap, fun a' hdvd ↦ ?_⟩
  exact completeOrthogonalIdempotents_comp_of_eq_zero
    (he.map (algebraMap R (Localization.Away (algebraMap A R a')))) f
    fun i hi ↦ algebraMap_eq_zero_of_mul_eq_zero _ (ha a' hdvd ⟨i, hi⟩)

/-- Let `c 0, …, c n` be complete orthogonal idempotents of `D` such that `D[1/c n]` is quasi-finite
at no prime over `p'`. If `D` is quasi-finite at a prime `s` over `p'`, then `c i ∉ s` for some `i <
n`. -/
private theorem exists_castSucc_notMem_of_quasiFiniteAt
    {A' D : Type*} [CommRing A'] [CommRing D] [Algebra A' D] (p' : Ideal A')
    {n : ℕ} {c : Fin (n + 1) → D} (hc : CompleteOrthogonalIdempotents c)
    (hlast : ∀ q : Ideal D, ∀ _ : q.IsPrime, q.LiesOver p' → c (Fin.last n) ∉ q →
      ¬ Algebra.QuasiFiniteAt A' q)
    (s : Ideal D) [s.IsPrime] [s.LiesOver p'] [Algebra.QuasiFiniteAt A' s] :
    ∃ i : Fin n, c i.castSucc ∉ s := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  refine hlast s inferInstance inferInstance (fun hmem ↦ ?_) inferInstance
  refine ‹s.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
  have hsum : (∑ i : Fin n, c i.castSucc) + c (Fin.last n) = 1 := by
    rw [← Fin.sum_univ_castSucc]
    exact hc.complete
  rw [← hsum]
  exact s.add_mem (Ideal.sum_mem _ fun i _ ↦ hall i) hmem

open Classical in
/-- Let `b 0, …, b n` be complete orthogonal idempotents of a finite `A'`-algebra `P` such that
`P[1/b n]` is quasi-finite at no prime over `p'`. Then the `b i`, `i < n`, for which `P[1/b i]` has
a prime over `p'` are complete in `P[1/a]`, for some `a ∉ p'` and its multiples. -/
theorem exists_notMem_forall_dvd_completeOrthogonalIdempotents_liesOver
    {A' P : Type*} [CommRing A'] [CommRing P] [Algebra A' P] [Module.Finite A' P]
    (p' : Ideal A') [p'.IsPrime] {n : ℕ} {b : Fin (n + 1) → P}
    (hb : CompleteOrthogonalIdempotents b)
    (hlast : ∀ q : Ideal P, ∀ _ : q.IsPrime, q.LiesOver p' → b (Fin.last n) ∉ q →
      ¬ Algebra.QuasiFiniteAt A' q) :
    ∃ a ∉ p', ∀ a' : A', a ∣ a' → CompleteOrthogonalIdempotents
      (fun l : {i : Fin n // ∃ q : Ideal P, ∃ _ : q.IsPrime, q.LiesOver p' ∧ b i.castSucc ∉ q} ↦
        algebraMap P (Localization.Away (algebraMap A' P a')) (b l.1.castSucc)) := by
  refine exists_notMem_forall_dvd_completeOrthogonalIdempotents_comp p' hb
    ((Function.Embedding.subtype _).trans Fin.castSuccEmb) ?_
  intro i
  induction i using Fin.lastCases with
  | last =>
    intro _ q hq hqp
    by_contra hmem
    exact hlast q hq hqp hmem inferInstance
  | cast k =>
    intro hi q hq hqp
    by_contra hmem
    exact hi ⟨⟨k, q, hq, hqp, hmem⟩, rfl⟩

/-- Let `P` be a finite `A'`-algebra, `E` an étale `P`-algebra with surjective `Spec E ⟶ Spec P`,
and `c 0, …, c n` complete orthogonal idempotents of `E` such that `E[1/c n]` is quasi-finite at no
prime over `p'`. Then every prime of `P` over `p'` has a prime of `E` over it that does not contain
`c i` for some `i < n`. -/
theorem exists_liesOver_notMem_castSucc
    {A' P E : Type*} [CommRing A'] [CommRing P] [CommRing E] [Algebra A' P] [Algebra A' E]
    [Algebra P E] [IsScalarTower A' P E] [Module.Finite A' P] [Algebra.Etale P E]
    (p' : Ideal A') {n : ℕ} {c : Fin (n + 1) → E}
    (hc : CompleteOrthogonalIdempotents c)
    (hlast : ∀ q : Ideal E, ∀ _ : q.IsPrime, q.LiesOver p' → c (Fin.last n) ∉ q →
      ¬ Algebra.QuasiFiniteAt A' q)
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap P E)))
    (t : Ideal P) [t.IsPrime] [t.LiesOver p'] :
    ∃ (s : Ideal E) (_ : s.IsPrime), s.LiesOver t ∧ ∃ i : Fin n, c i.castSucc ∉ s := by
  obtain ⟨s, hs⟩ := hsurj ⟨t, ‹t.IsPrime›⟩
  have hsp : s.asIdeal.IsPrime := s.2
  have hover : s.asIdeal.LiesOver t :=
    ⟨show t = Ideal.comap (algebraMap P E) s.asIdeal from (congrArg PrimeSpectrum.asIdeal hs).symm⟩
  have : Algebra.QuasiFinite A' E := Algebra.QuasiFinite.trans A' P E
  have hop : s.asIdeal.LiesOver p' := Ideal.LiesOver.trans s.asIdeal t p'
  exact ⟨s.asIdeal, hsp, hover, exists_castSucc_notMem_of_quasiFiniteAt p' hc hlast s.asIdeal⟩

end Shrinking

section BaseChange

open TensorProduct

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- If `B` is finite over `A` and `C` is étale over `B`, then `B × C` is of finite type over `A`. -/
theorem finiteType_prod_of_etale {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [Module.Finite A B] [Algebra.Etale B C] :
    Algebra.FiniteType A (B × C) := by
  have : Algebra.FiniteType A C := .trans (S := B) inferInstance inferInstance
  infer_instance

/-- The isomorphism `(A' ⊗_A B) ⊗_B C ≅ A' ⊗_A C` of `A'`-algebras. -/
noncomputable def tensorCancelMid (A B C A' : Type*) [CommRing A] [CommRing B] [CommRing C]
    [CommRing A'] [Algebra A B] [Algebra A C] [Algebra A A'] [Algebra B C]
    [IsScalarTower A B C] :
    ((A' ⊗[A] B) ⊗[B] C) ≃ₐ[A'] A' ⊗[A] C :=
  AlgEquiv.ofRingEquiv (f :=
    ((((Algebra.TensorProduct.comm B (A' ⊗[A] B) C).trans
        (Algebra.TensorProduct.congr AlgEquiv.refl
          (Algebra.TensorProduct.commRight A B A').symm)).trans
      (Algebra.TensorProduct.cancelBaseChange A B B C A')).toRingEquiv).trans
      (Algebra.TensorProduct.commRight A A' C).symm.toRingEquiv)
    (fun x ↦ by simp)

/-- Let `C` be étale over `B` with `Spec C ⟶ Spec B` surjective. Then `Spec ((A' ⊗_A B) ⊗_B C) ⟶
Spec (A' ⊗_A B)` is surjective. -/
theorem surjective_comap_tensorBaseChange {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra.Etale B C] (A' : Type u) [CommRing A'] [Algebra A A']
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap B C))) :
    Function.Surjective
      (PrimeSpectrum.comap (algebraMap (A' ⊗[A] B) ((A' ⊗[A] B) ⊗[B] C))) := by
  have : Module.FaithfullyFlat B C := Module.FaithfullyFlat.of_comap_surjective hsurj
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat

/-- Let `B` be finite over `A`, `C` étale over `B`, and `p` a prime of `A`. There are an étale
`A`-algebra `A'`, a prime `p'` over `p`, and complete orthogonal idempotents `b i` of `P = A' ⊗_A B`
and `c i` of `P ⊗_B C`, for `i ≤ n`, such that for `i < n` the localizations at `b i` and `c i` are
finite over `A'` with at most one prime over `p'`, whose residue field is purely inseparable over
`κ(p')`, and those at `b n` and `c n` are quasi-finite at no prime over `p'`. -/
theorem exists_etale_completeOrthogonalIdempotents_tensorBaseChange
    {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [Module.Finite A B] [Algebra.Etale B C] (p : Ideal A) [p.IsPrime] :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (p' : Ideal A') (_ : p'.IsPrime) (_ : p'.LiesOver p) (n : ℕ)
      (b : Fin (n + 1) → A' ⊗[A] B) (c : Fin (n + 1) → (A' ⊗[A] B) ⊗[B] C)
      (_ : CompleteOrthogonalIdempotents b) (_ : CompleteOrthogonalIdempotents c),
      ((∀ i : Fin n, Module.Finite A' (Localization.Away (b i.castSucc))) ∧
        (∀ (i : Fin n) (q₁ q₂ : Ideal (A' ⊗[A] B)), ∀ _ : q₁.IsPrime, ∀ _ : q₂.IsPrime,
          q₁.LiesOver p' → q₂.LiesOver p' → b i.castSucc ∉ q₁ → b i.castSucc ∉ q₂ → q₁ = q₂) ∧
        (∀ (i : Fin n) (q : Ideal (A' ⊗[A] B)), ∀ _ : q.IsPrime, ∀ _ : q.LiesOver p',
          b i.castSucc ∉ q →
          letI := Localization.AtPrime.algebraOfLiesOver p' q
          IsPurelyInseparable p'.ResidueField q.ResidueField) ∧
        (∀ q : Ideal (A' ⊗[A] B), ∀ _ : q.IsPrime, q.LiesOver p' → b (Fin.last n) ∉ q →
          ¬ Algebra.QuasiFiniteAt A' q)) ∧
      ((∀ i : Fin n, Module.Finite A' (Localization.Away (c i.castSucc))) ∧
        (∀ (i : Fin n) (q₁ q₂ : Ideal ((A' ⊗[A] B) ⊗[B] C)), ∀ _ : q₁.IsPrime, ∀ _ : q₂.IsPrime,
          q₁.LiesOver p' → q₂.LiesOver p' → c i.castSucc ∉ q₁ → c i.castSucc ∉ q₂ → q₁ = q₂) ∧
        (∀ (i : Fin n) (q : Ideal ((A' ⊗[A] B) ⊗[B] C)), ∀ _ : q.IsPrime, ∀ _ : q.LiesOver p',
          c i.castSucc ∉ q →
          letI := Localization.AtPrime.algebraOfLiesOver p' q
          IsPurelyInseparable p'.ResidueField q.ResidueField) ∧
        (∀ q : Ideal ((A' ⊗[A] B) ⊗[B] C), ∀ _ : q.IsPrime, q.LiesOver p' →
          c (Fin.last n) ∉ q → ¬ Algebra.QuasiFiniteAt A' q)) := by
  have : Algebra.FiniteType A (B × C) := finiteType_prod_of_etale
  obtain ⟨A', _, _, _, p', _, _, n, e, hco, r, hrp, hro, hfin, hnot, huniq, hres, hlast⟩ :=
    Algebra.exists_etale_completeOrthogonalIdempotents_finite_isPurelyInseparable
      (R := A) (S := B × C) p
  let ι : A' ⊗[A] (B × C) ≃ₐ[A'] (A' ⊗[A] B) × (A' ⊗[A] C) :=
    Algebra.TensorProduct.prodRight A A' A' B C
  let ε : (A' ⊗[A] C) ≃ₐ[A'] ((A' ⊗[A] B) ⊗[B] C) := (tensorCancelMid A B C A').symm
  let πB : A' ⊗[A] (B × C) →ₐ[A'] A' ⊗[A] B := (AlgHom.fst A' _ _).comp ι.toAlgHom
  let πC : A' ⊗[A] (B × C) →ₐ[A'] ((A' ⊗[A] B) ⊗[B] C) :=
    ε.toAlgHom.comp ((AlgHom.snd A' _ _).comp ι.toAlgHom)
  have hBsurj : Function.Surjective πB := Prod.fst_surjective.comp ι.surjective
  have hCsurj : Function.Surjective πC :=
    ε.surjective.comp (Prod.snd_surjective.comp ι.surjective)
  refine ⟨A', ‹_›, ‹_›, ‹_›, p', ‹_›, ‹_›, n, fun i ↦ πB (e i), fun i ↦ πC (e i),
    hco.map πB.toRingHom, hco.map πC.toRingHom, ?_, ?_⟩
  · refine localStructure_image_of_surjective p' e hco.idem r hrp hro hfin huniq
      (fun i ↦ (hres i).2) hlast πB hBsurj ?_
    intro q hq hqfa
    exact quasiFiniteAt_comap_fst_comp ι q
  · refine localStructure_image_of_surjective p' e hco.idem r hrp hro hfin huniq
      (fun i ↦ (hres i).2) hlast πC hCsurj ?_
    intro q hq hqfa
    have : (q.comap ε.toRingHom).IsPrime := hq.comap _
    have : Algebra.QuasiFiniteAt A' (q.comap ε.toRingHom) :=
      Algebra.QuasiFiniteAt.comap_algEquiv _ ε
    exact quasiFiniteAt_comap_snd_comp ι (q.comap ε.toRingHom)

end BaseChange

section Decomposition

/-- An algebra with complete orthogonal idempotents `e l` is the product of the quotients `R / (1 -
e l)`. -/
noncomputable def completeOrthogonalIdempotentsAlgEquivPi {A R : Type*} [CommRing A] [CommRing R]
    [Algebra A R] {L : Type*} [Fintype L] {e : L → R} (he : CompleteOrthogonalIdempotents e) :
    R ≃ₐ[A] (∀ l, R ⧸ Ideal.span {1 - e l}) :=
  AlgEquiv.ofBijective (AlgHom.pi fun l ↦ Ideal.Quotient.mkₐ A (Ideal.span {1 - e l}))
    he.bijective_pi

/-- The components of `completeOrthogonalIdempotentsAlgEquivPi` are the quotient maps. -/
@[simp]
theorem completeOrthogonalIdempotentsAlgEquivPi_apply {A R : Type*} [CommRing A] [CommRing R]
    [Algebra A R] {L : Type*} [Fintype L] {e : L → R} (he : CompleteOrthogonalIdempotents e)
    (x : R) (l : L) :
    completeOrthogonalIdempotentsAlgEquivPi (A := A) he x l = Ideal.Quotient.mk _ x := rfl

end Decomposition

section LocalizationBaseChange

open TensorProduct

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (a : R)

/-- The localization of `S` at the image of `a ∈ R` is that at the image of the powers of `a`. -/
instance isLocalization_away_algebraMap :
    IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers a))
      (Localization.Away (algebraMap R S a)) := by
  rw [Algebra.algebraMapSubmonoid_powers]; infer_instance

/-- For `a ∈ R`, the ring `S[1/a]` is an algebra over `R[1/a]`. -/
noncomputable instance awayAlgebra :
    Algebra (Localization.Away a) (Localization.Away (algebraMap R S a)) :=
  localizationAlgebra (Submonoid.powers a) S

/-- The scalar tower `R`, `R[1/a]`, `S[1/a]`. -/
instance isScalarTower_away :
    IsScalarTower R (Localization.Away a) (Localization.Away (algebraMap R S a)) :=
  isScalarTower_localizationAlgebra (Submonoid.powers a) S

/-- The localizations of `S` at the image of the powers of `a` and at the image of `a` are
isomorphic over `R[1/a]`. -/
noncomputable def awayAlgEquiv :
    Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a)) ≃ₐ[Localization.Away a]
      Localization.Away (algebraMap R S a) :=
  AlgEquiv.ofRingEquiv (f := (IsLocalization.algEquiv
      (Algebra.algebraMapSubmonoid S (Submonoid.powers a))
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a)))
      (Localization.Away (algebraMap R S a))).toRingEquiv) <| fun x ↦ by
    refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers a)
      (j := (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid S (Submonoid.powers a))
          (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a)))
          (Localization.Away (algebraMap R S a))).toRingEquiv.toRingHom.comp
        (algebraMap (Localization.Away a)
          (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a)))))
      (k := algebraMap (Localization.Away a) (Localization.Away (algebraMap R S a)))
      (RingHom.ext fun y ↦ ?_)) x
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      AlgEquiv.coe_toRingEquiv, RingHom.coe_coe]
    rw [← IsScalarTower.algebraMap_apply R (Localization.Away a)
        (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a))),
      ← IsScalarTower.algebraMap_apply R (Localization.Away a)
        (Localization.Away (algebraMap R S a)),
      IsScalarTower.algebraMap_apply R S
        (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers a))),
      AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply R S (Localization.Away (algebraMap R S a))]

/-- `awayAlgEquiv` is the identity on `S`. -/
@[simp]
theorem awayAlgEquiv_algebraMap (s : S) :
    awayAlgEquiv R S a (algebraMap S _ s) = algebraMap S (Localization.Away (algebraMap R S a)) s :=
  (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid S (Submonoid.powers a)) _ _).commutes s

/-- The isomorphism `A'[1/a] ⊗_A B ≅ (A' ⊗_A B)[1/a]` of `A'[1/a]`-algebras. -/
noncomputable def tensorLocalizationAwayEquiv (A A' B : Type*) [CommRing A] [CommRing A']
    [CommRing B] [Algebra A A'] [Algebra A B] (a : A') :
    (Localization.Away a ⊗[A] B) ≃ₐ[Localization.Away a]
      Localization.Away (algebraMap A' (A' ⊗[A] B) a) :=
  (Algebra.TensorProduct.cancelBaseChange A A' (Localization.Away a)
      (Localization.Away a) B).symm.trans
    ((Localization.tensorRightAlgEquiv (Submonoid.powers a) (A' ⊗[A] B)).trans
      (awayAlgEquiv A' (A' ⊗[A] B) a))

/-- `tensorLocalizationAwayEquiv` maps `1 ⊗ x` to `1 ⊗ x`. -/
theorem tensorLocalizationAwayEquiv_one_tmul (A A' B : Type*) [CommRing A] [CommRing A']
    [CommRing B] [Algebra A A'] [Algebra A B] (a : A') (x : B) :
    tensorLocalizationAwayEquiv A A' B a ((1 : Localization.Away a) ⊗ₜ[A] x) =
      algebraMap (A' ⊗[A] B) (Localization.Away (algebraMap A' (A' ⊗[A] B) a))
        (Algebra.TensorProduct.includeRight x) := by
  simp only [tensorLocalizationAwayEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Localization.tensorRightAlgEquiv_apply_one_tmul, awayAlgEquiv_algebraMap,
    Algebra.TensorProduct.includeRight_apply]

end LocalizationBaseChange

end DCAG.EtaleCohomology
