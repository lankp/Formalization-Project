/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/Finiteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.GradedAlgebra.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocus
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.ReesModel
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.MoreOnAlgebra.Flat.GradedFinitePresentation
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Smooth.Fiber
import Preliminaries.CommutativeAlgebra.Flat.RegularSequenceOverBase
import Preliminaries.MoreOnAlgebra.FlatQuotient
import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Quasiregular

/-!
# Finite presentation of flat modules and algebras

Let finitely many localizations of a ring `R` at prime ideals detect its elements, for example let
`R` be a domain.  A finite module over `R[x₁, …, x_n]` that is flat over `R` and finitely presented
locally on `Spec R` is finitely presented.  A graded version follows, and with it Nagata's theorem:
a flat algebra of finite type over a valuation ring is finitely presented.

## Main definitions

* `HasFiniteDetectingPrimes`: the condition on `R`.

## Main results

* `Module.finitePresentation_of_flat_of_localized`: modules over a polynomial ring.
* `finitePresentation_of_flat_of_finiteType_of_finite_degreeZero`: graded algebras and modules.
* `finitePresentation_of_flat_of_finiteType_of_valuationRing`: algebras and modules over a
  valuation ring.
* `essentiallyOfFinitePresentation_and_finitePresentation_of_flat_of_valuationRing`: algebras
  essentially of finite type.

## Implementation notes

Algebras are graded by `ℕ` and modules by `ℤ`.  The action of `ℕ` on `ℤ` is `natVAddInt`.  The
theorem on valuation rings is that on graded algebras for the Rees algebra of
`CommutativeAlgebra.GradedAlgebra.ReesModel`.

## References

* [Stacks Project, Tag 053A](https://stacks.math.columbia.edu/tag/053A)
* [Stacks Project, Tag 053D](https://stacks.math.columbia.edu/tag/053D)
* [Stacks Project, Tag 053E](https://stacks.math.columbia.edu/tag/053E)
* [Stacks Project, Tag 0GSE](https://stacks.math.columbia.edu/tag/0GSE)
-/

universe u v w

@[expose] public section

open TensorProduct

attribute [local instance] natVAddInt

/-- The action of `ℕ` on `ℤ` is addition. -/
private theorem natVAdd_eq (n : ℕ) (d : ℤ) : n +ᵥ d = (n : ℤ) + d := rfl

/-- The localizations of `R` at finitely many prime ideals detect its elements: the map from `R` to
their product is injective. -/
def HasFiniteDetectingPrimes (R : Type u) [CommRing R] : Prop :=
  ∃ primes : Finset (PrimeSpectrum R),
    Function.Injective fun r : R ↦ fun p : primes ↦
      algebraMap R (Localization.AtPrime p.1.asIdeal) r

/-- The elements of a domain are detected by its fraction field. -/
theorem HasFiniteDetectingPrimes.of_isDomain (R : Type u) [CommRing R] [IsDomain R] :
    HasFiniteDetectingPrimes R := by
  let p : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  refine ⟨{p}, fun x y hxy ↦ ?_⟩
  apply IsLocalization.injective (M := p.asIdeal.primeCompl)
    (Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl_le_nonZeroDivisors
  exact congrFun hxy ⟨p, Finset.mem_singleton_self p⟩

/-- Let `S` be finite over `P`. An `S`-module that is finitely presented over `P` is finitely
presented over `S`. -/
private theorem finitePresentation_of_restrictScalars_of_finite
    {P : Type*} {S : Type*} {M : Type*} [CommRing P] [Ring S]
    [Algebra P S] [AddCommGroup M] [Module S M] [Module P M]
    [IsScalarTower P S M] [Module.Finite P S]
    [Module.FinitePresentation P M] :
    Module.FinitePresentation S M := by
  classical
  have : Module.Finite S M := Module.Finite.of_restrictScalars_finite P S M
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' S M
  have hker : (LinearMap.ker (f.restrictScalars P)).FG :=
    Module.FinitePresentation.fg_ker (f.restrictScalars P) hf
  have hkerS : (LinearMap.ker f).FG := by
    rw [← Module.Finite.iff_fg] at hker ⊢
    have hkerP : Module.Finite P (LinearMap.ker f) := by
      rw [show LinearMap.ker (f.restrictScalars P) =
        (LinearMap.ker f).restrictScalars P from rfl] at hker
      exact hker
    exact Module.Finite.of_restrictScalars_finite P S _
  exact Module.finitePresentation_of_surjective f hf hkerS

/-- A torsion-free module over a valuation ring is flat. -/
@[ega "0 6.3.4" "converse when A is a DVR", sga "1 IV 1.3" "(ii)"]
theorem Module.Flat.of_isTorsionFree_of_valuationRing
    {A : Type*} {X : Type*} [CommRing A] [IsDomain A] [ValuationRing A]
    [AddCommGroup X] [Module A X] [Module.IsTorsionFree A X] :
    Module.Flat A X := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  infer_instance

/-- The quotient of a finitely presented module by a finitely generated submodule is finitely
presented. -/
private theorem finitePresentation_quotient_of_fg
    {P : Type*} [CommRing P] {F : Type*}
    [AddCommGroup F] [Module P F] [Module.FinitePresentation P F]
    (K : Submodule P F) (hK : K.FG) :
    Module.FinitePresentation P (F ⧸ K) := by
  apply Module.finitePresentation_of_surjective K.mkQ K.mkQ_surjective
  simpa only [Submodule.ker_mkQ] using hK

/-- Let `L` be a submodule of the kernel of `f`, and let every element of the kernel have a multiple
in `L` by an element of `U`. Then the localization at `U` of the quotient by `L` embeds in that of
the target. -/
private theorem injective_map_liftQ {S N M : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    [AddCommGroup M] [Module S M] (U : Submonoid S) (f : N →ₗ[S] M) (L : Submodule S N)
    (hL : L ≤ LinearMap.ker f) (h : ∀ x ∈ LinearMap.ker f, ∃ t ∈ U, t • x ∈ L) :
    Function.Injective (LocalizedModule.map U (L.liftQ f hL)) := by
  refine Submodule.localized_liftQ_injective U f L hL fun x hx ↦ ?_
  obtain ⟨t, htU, ht⟩ := h x hx
  refine (IsLocalizedModule.eq_zero_iff U (LocalizedModule.mkLinearMap U (N ⧸ L))).2 ⟨⟨t, htU⟩, ?_⟩
  change t • L.mkQ x = 0
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero L).2 ht

/-- Let `M` be a finite `S`-module that is finitely presented locally at finitely many prime ideals
of `R`. Then `M` is a quotient of `S ^ k` such that the relations have multiples, by elements
outside these prime ideals, in a finitely generated module of relations. -/
private theorem exists_fg_le_ker {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] [Module.Finite S M] (ps : Finset (PrimeSpectrum R))
    (hlocal : ∀ p : PrimeSpectrum R, Module.FinitePresentation
      (Localization (Algebra.algebraMapSubmonoid S p.asIdeal.primeCompl))
      (LocalizedModule (Algebra.algebraMapSubmonoid S p.asIdeal.primeCompl) M)) :
    ∃ (k : ℕ) (f : (Fin k → S) →ₗ[S] M) (L : Submodule S (Fin k → S)), Function.Surjective f ∧
      L ≤ LinearMap.ker f ∧ L.FG ∧ ∀ p ∈ ps, ∀ x ∈ LinearMap.ker f,
        ∃ r ∈ p.asIdeal.primeCompl, algebraMap R S r • x ∈ L := by
  let T (p : PrimeSpectrum R) : Submonoid S := Algebra.algebraMapSubmonoid S p.asIdeal.primeCompl
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' S M
  obtain ⟨L, hL, hLfg, hLeq⟩ := Submodule.exists_fg_le_forall_localized_eq (fun i : ps ↦ T i)
    (LinearMap.ker f) fun i ↦ have := hlocal i; Submodule.fg_localized_ker (T i) f hf
  refine ⟨k, f, L, hf, hL, hLfg, fun p hp x hx ↦ ?_⟩
  obtain ⟨⟨_, r, hr, rfl⟩, ht⟩ :=
    Submodule.exists_smul_mem_of_localized_le (T p) (hLeq ⟨p, hp⟩).ge hx
  exact ⟨r, hr, ht⟩

/-- Under the hypotheses of the next theorem let `M` be flat over `R` at a prime ideal `q` of `S`.
Then `M` is finitely presented and flat over `R` on a neighbourhood of `q`. -/
private theorem exists_away_finitePresentation
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [AddCommGroup M]
    [Module S M] [Module R M] [IsScalarTower R S M]
    (primes : Finset (PrimeSpectrum R))
    (hprimes : Function.Injective (fun r : R ↦ fun p : primes ↦
      algebraMap R (Localization.AtPrime p.1.asIdeal) r))
    [Module.Finite S M]
    (hlocal : ∀ p : PrimeSpectrum R,
      Module.FinitePresentation
        (Localization (Algebra.algebraMapSubmonoid S
          p.asIdeal.primeCompl))
        (LocalizedModule (Algebra.algebraMapSubmonoid S
          p.asIdeal.primeCompl) M))
    (q : PrimeSpectrum S)
    (hflat : Module.Flat R (LocalizedModule.AtPrime q.asIdeal M)) :
    ∃ g ∉ q.asIdeal, Module.FinitePresentation (Localization.Away g)
      (LocalizedModule.Away g M) ∧ Module.Flat R (LocalizedModule.Away g M) := by
  classical
  let p : PrimeSpectrum R := PrimeSpectrum.comap (algebraMap R S) q
  obtain ⟨k, f, L, hf, hL, hLfg, hden⟩ := exists_fg_le_ker (insert p primes) hlocal
  have hfp : Module.FinitePresentation S ((Fin k → S) ⧸ L) :=
    finitePresentation_quotient_of_fg L hLfg
  let f' := L.liftQ f hL
  have hf' : Function.Surjective f' := fun m ↦ (hf m).imp' L.mkQ fun _ ↦ id
  have hqi := injective_map_liftQ q.asIdeal.primeCompl f L hL fun x hx ↦
    let ⟨r, hr, h⟩ := hden p (Finset.mem_insert_self p primes) x hx
    ⟨algebraMap R S r, hr, h⟩
  have hflatq : Module.Flat R (LocalizedModule.AtPrime q.asIdeal ((Fin k → S) ⧸ L)) :=
    .of_linearEquiv ((LinearEquiv.ofBijective _
      ⟨hqi, LocalizedModule.map_surjective q.asIdeal.primeCompl f' hf'⟩).restrictScalars R)
  obtain ⟨g, hg, hflatg⟩ := Module.exists_away_flat_of_flat_atPrime (R := R) q hflatq
  have hgi : Function.Injective (LocalizedModule.map (Submonoid.powers g) f') := by
    refine Submodule.localized_liftQ_injective (Submonoid.powers g) f L hL fun x hx ↦ ?_
    apply Module.eq_zero_of_forall_exists_smul_eq_zero_of_flat
      (fun i : primes ↦ i.1.asIdeal.primeCompl) hprimes
    intro i
    obtain ⟨r, hr, h⟩ := hden i (Finset.mem_insert_of_mem i.property) x hx
    refine ⟨⟨r, hr⟩, ?_⟩
    rw [← algebraMap_smul S r, LocalizedModule.smul'_mk, ← map_smul]
    rw [show L.mkQ (algebraMap R S r • x) = 0 from (Submodule.Quotient.mk_eq_zero L).2 h]
    exact LocalizedModule.zero_mk _
  have e := LinearEquiv.ofBijective (LocalizedModule.map (Submonoid.powers g) f')
    ⟨hgi, LocalizedModule.map_surjective (Submonoid.powers g) f' hf'⟩
  exact ⟨g, hg, .of_equiv e, .of_linearEquiv (e.restrictScalars R).symm⟩

/-- Let finitely many localizations of `R` detect its elements. A finite module over `R[x₁, …, x_n]`
that is flat over `R` and finitely presented after localization at every prime ideal of `R` is
finitely presented. -/
@[stacks 053A]
theorem Module.finitePresentation_of_flat_of_localized
    {R : Type u} [CommRing R] {n : ℕ} {M : Type v} [AddCommGroup M]
    [Module (MvPolynomial (Fin n) R) M] [Module R M]
    [IsScalarTower R (MvPolynomial (Fin n) R) M]
    (hprimes : HasFiniteDetectingPrimes R)
    [Module.Finite (MvPolynomial (Fin n) R) M] [Module.Flat R M]
    (hlocal : ∀ p : PrimeSpectrum R,
      Module.FinitePresentation
        (Localization (Algebra.algebraMapSubmonoid (MvPolynomial (Fin n) R)
          p.asIdeal.primeCompl))
        (LocalizedModule (Algebra.algebraMapSubmonoid (MvPolynomial (Fin n) R)
          p.asIdeal.primeCompl) M)) :
    Module.FinitePresentation (MvPolynomial (Fin n) R) M := by
  classical
  obtain ⟨primes, hprimes⟩ := hprimes
  let s : Set (MvPolynomial (Fin n) R) := {g |
    Module.FinitePresentation (Localization.Away g) (LocalizedModule.Away g M)}
  have hs : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal (Ideal.span s) hne
    obtain ⟨g, hgq, hgf, -⟩ :=
      exists_away_finitePresentation primes hprimes hlocal ⟨q, hq.isPrime⟩
        (Module.Flat.of_isLocalizedModule_of_tower (Ideal.primeCompl q)
          (LocalizedModule.mkLinearMap (Ideal.primeCompl q) M))
    exact hgq (hle (Ideal.subset_span hgf))
  exact Module.FinitePresentation.of_localizationSpan s hs (fun g ↦ g.property)

/-! ### Graded algebras and modules -/

/-- If the variables are mapped to homogeneous elements of their degrees, weighted homogeneous
polynomials are mapped to homogeneous elements. -/
private theorem aeval_mem_graded
    {R S σ ι : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [AddCommMonoid ι] (𝒜 : ι → Submodule R S) [SetLike.GradedMonoid 𝒜]
    (w : σ → ι) (x : σ → S) (hx : ∀ i, x i ∈ 𝒜 (w i))
    {d : ι} {f : MvPolynomial σ R}
    (hf : f ∈ MvPolynomial.weightedHomogeneousSubmodule R w d) :
    MvPolynomial.aeval x f ∈ 𝒜 d := by
  classical
  rw [f.as_sum, map_sum]
  apply Submodule.sum_mem
  intro k hk
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  apply Submodule.smul_mem
  have hd := hf (MvPolynomial.mem_support_iff.mp hk)
  rw [← hd, Finsupp.weight_apply]
  exact SetLike.prod_pow_mem_graded 𝒜 w x k (fun i _ ↦ hx i)

/-- Let `S` be generated over a finite `R`-algebra `B` by elements that lie in the image of an
`R`-algebra `P`. Then `S` is integral over `P`. -/
private theorem isIntegral_of_adjoin_eq_top {R B P S : Type*} [CommRing R] [CommRing B] [CommRing P]
    [CommRing S] [Algebra R B] [Algebra R P] [Algebra R S] [Algebra B S] [Algebra P S]
    [IsScalarTower R B S] [IsScalarTower R P S] [Module.Finite R B] {s : Set S}
    (hs : Algebra.adjoin B s = ⊤) (h : ∀ z ∈ s, z ∈ Set.range (algebraMap P S)) :
    Algebra.IsIntegral P S := by
  refine ⟨fun z ↦ ?_⟩
  have hz : z ∈ Algebra.adjoin B s := hs ▸ Algebra.mem_top
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨x, rfl⟩ := h z hz
    exact isIntegral_algebraMap
  | algebraMap a =>
    exact (IsIntegral.map (IsScalarTower.toAlgHom R B S) (IsIntegral.of_finite R a)).tower_top
  | add a b _ _ ha hb => exact ha.add hb
  | mul a b _ _ ha hb => exact ha.mul hb

/-- An algebra of finite type, graded in degrees `≥ 0` with a finite part of degree zero, is a
finite module over a polynomial ring whose variables have positive degrees. -/
private theorem exists_finite_weightedPolynomial
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (𝒜 : ℤ → Submodule R S) [GradedAlgebra 𝒜]
    (hnonnegative : ∀ d < 0, 𝒜 d = ⊥)
    [Algebra.FiniteType R S] [Module.Finite R (𝒜 0)] :
    ∃ (n : ℕ) (w : Fin n → ℤ) (φ : MvPolynomial (Fin n) R →ₐ[R] S),
      (∀ i, 0 < w i) ∧
      (∀ d f, f ∈ MvPolynomial.weightedHomogeneousSubmodule R w d → φ f ∈ 𝒜 d) ∧
      (let : Module (MvPolynomial (Fin n) R) S := Module.compHom S φ.toRingHom
       Module.Finite (MvPolynomial (Fin n) R) S) := by
  classical
  have : IsScalarTower R (𝒜 0) S :=
    { smul_assoc := fun _ _ _ ↦ by simp [Algebra.smul_def, mul_assoc] }
  have : Algebra.FiniteType (𝒜 0) S := Algebra.FiniteType.of_restrictScalars_finiteType R _ _
  obtain ⟨s, hs, hdeg⟩ := GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous_ne_zero 𝒜
  have hpos : ∀ i : s, ∃ d : ℤ, 0 < d ∧ (i : S) ∈ 𝒜 d := by
    intro i
    obtain ⟨d, hd, hi⟩ := hdeg i i.2
    by_cases h : 0 < d
    · exact ⟨d, h, hi⟩
    · have hi0 : (i : S) = 0 := by simpa [hnonnegative d (by lia)] using hi
      exact ⟨1, by lia, hi0 ▸ (𝒜 1).zero_mem⟩
  choose w hw hx using hpos
  let e := Fintype.equivFin s
  let x : Fin (Fintype.card s) → S := fun i ↦ (e.symm i : S)
  let φ : MvPolynomial (Fin (Fintype.card s)) R →ₐ[R] S := MvPolynomial.aeval x
  refine ⟨Fintype.card s, w ∘ e.symm, φ, fun i ↦ hw _, ?_, ?_⟩
  · intro d f hf
    exact aeval_mem_graded 𝒜 _ x (fun i ↦ hx _) hf
  · let P := MvPolynomial (Fin (Fintype.card s)) R
    let : Algebra P S := φ.toRingHom.toAlgebra
    have : IsScalarTower R P S := IsScalarTower.of_algebraMap_eq (fun r ↦ (φ.commutes r).symm)
    have : Algebra.FiniteType P S := Algebra.FiniteType.of_restrictScalars_finiteType R _ _
    have : Algebra.IsIntegral P S := isIntegral_of_adjoin_eq_top (R := R) hs fun z hz ↦
      ⟨MvPolynomial.X (e ⟨z, hz⟩), (MvPolynomial.aeval_X _ _).trans (by simp [x])⟩
    exact Algebra.IsIntegral.finite

section BaseChange

variable {R M σ : Type*} (A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module (MvPolynomial σ R) M]
  [IsScalarTower R (MvPolynomial σ R) M]

variable (R M σ) in
/-- The action of `A[X]` on `A ⊗ M` for a module `M` over `R[X]`, as a homomorphism. -/
private noncomputable def baseChangeEnd : MvPolynomial σ A →ₐ[A] Module.End A (A ⊗[R] M) :=
  (AlgHom.liftEquiv R A (MvPolynomial σ R) (Module.End A (A ⊗[R] M))
    ((Module.End.baseChangeHom R A M).comp (Algebra.lsmul R R M))).comp
      (MvPolynomial.algebraTensorAlgEquiv R A).symm.toAlgHom

variable (R M σ) in
/-- The base change `A ⊗ M` of a module `M` over `R[X]` as a module over `A[X]`. It is an
abbreviation, since instances are made from it. -/
private noncomputable abbrev baseChangeModule : Module (MvPolynomial σ A) (A ⊗[R] M) :=
  Module.compHom _ (baseChangeEnd R M σ A).toRingHom

private theorem baseChangeEnd_monomial (a : A) (k : σ →₀ ℕ) (m : M) :
    baseChangeEnd R M σ A (MvPolynomial.monomial k a) (1 ⊗ₜ[R] m) =
      a ⊗ₜ[R] ((MvPolynomial.monomial k 1 : MvPolynomial σ R) • m) := by
  change (AlgHom.liftEquiv R A (MvPolynomial σ R) (Module.End A (A ⊗[R] M)) _)
    ((MvPolynomial.algebraTensorAlgEquiv R A).symm (MvPolynomial.monomial k a)) (1 ⊗ₜ[R] m) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_symm_monomial, AlgHom.liftEquiv_tmul]
  change a • ((1 : A) ⊗ₜ[R] ((MvPolynomial.monomial k 1 : MvPolynomial σ R) • m)) = _
  simp [smul_tmul']

private theorem baseChangeEnd_map (f : MvPolynomial σ R) (m : M) :
    baseChangeEnd R M σ A (MvPolynomial.map (algebraMap R A) f) (1 ⊗ₜ[R] m) =
      1 ⊗ₜ[R] (f • m) := by
  change (AlgHom.liftEquiv R A (MvPolynomial σ R) (Module.End A (A ⊗[R] M)) _)
    ((MvPolynomial.algebraTensorAlgEquiv R A).symm (MvPolynomial.map (algebraMap R A) f))
      (1 ⊗ₜ[R] m) = _
  rw [MvPolynomial.algebraTensorAlgEquiv_symm_map, AlgHom.liftEquiv_tmul, one_smul]
  exact AlgebraTensorModule.lTensor_tmul ..

private theorem isScalarTower_baseChangeModule :
    letI := baseChangeModule R M σ A
    IsScalarTower A (MvPolynomial σ A) (A ⊗[R] M) := by
  let := baseChangeModule R M σ A
  exact .of_algebraMap_smul fun a m ↦ congr($((baseChangeEnd R M σ A).commutes a) m)

/-- The base change of a finite module over `R[X]` is finite over `A[X]`. -/
private theorem finite_baseChangeModule [Module.Finite (MvPolynomial σ R) M] :
    letI := baseChangeModule R M σ A
    Module.Finite (MvPolynomial σ A) (A ⊗[R] M) := by
  let := baseChangeModule R M σ A
  have := isScalarTower_baseChangeModule (R := R) (M := M) (σ := σ) A
  let : Algebra (MvPolynomial σ R) (MvPolynomial σ A) := MvPolynomial.algebraMvPolynomial
  let : Module (MvPolynomial σ R) (A ⊗[R] M) := Module.compHom _ (algebraMap _ (MvPolynomial σ A))
  have : IsScalarTower (MvPolynomial σ R) (MvPolynomial σ A) (A ⊗[R] M) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let f : M →ₗ[MvPolynomial σ R] A ⊗[R] M :=
    { toFun m := 1 ⊗ₜ[R] m
      map_add' := tmul_add _
      map_smul' p m := (baseChangeEnd_map A p m).symm }
  refine Module.Finite.of_surjective (f.liftBaseChange (MvPolynomial σ A)) fun y ↦ ?_
  induction y using TensorProduct.inductionOn with
  | tmul a m =>
    refine ⟨MvPolynomial.C a ⊗ₜ m, ?_⟩
    change (algebraMap A (MvPolynomial σ A) a) • (1 ⊗ₜ[R] m : A ⊗[R] M) = a ⊗ₜ[R] m
    rw [algebraMap_smul]
    simp [smul_tmul']
  | add y z hy hz =>
    obtain ⟨y', rfl⟩ := hy
    obtain ⟨z', rfl⟩ := hz
    exact ⟨y' + z', map_add _ _ _⟩

/-- The base change of a graded module over `R[X]` is graded over `A[X]`. -/
private theorem gradedSMul_baseChangeModule {ι : Type*} [AddCommMonoid ι] (w : σ → ι)
    (ℳ : ι → Submodule R M)
    [SetLike.GradedSMul (MvPolynomial.weightedHomogeneousSubmodule R w) ℳ] :
    letI := baseChangeModule R M σ A
    SetLike.GradedSMul (MvPolynomial.weightedHomogeneousSubmodule A w)
      (fun d ↦ (ℳ d).baseChange A) := by
  let := baseChangeModule R M σ A
  have := isScalarTower_baseChangeModule (R := R) (M := M) (σ := σ) A
  refine ⟨fun {i j p m} hp hm ↦ ?_⟩
  rw [Submodule.baseChange_eq_span] at hm
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨m, hm, rfl⟩ := hm
    rw [p.as_sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    change baseChangeEnd R M σ A (MvPolynomial.monomial k (p.coeff k)) (1 ⊗ₜ[R] m) ∈ _
    rw [baseChangeEnd_monomial]
    refine Submodule.tmul_mem_baseChange_of_mem _ (SetLike.GradedSMul.smul_mem
      (A := MvPolynomial.weightedHomogeneousSubmodule R w) (B := ℳ)
      (MvPolynomial.isWeightedHomogeneous_monomial w k 1
        (hp (MvPolynomial.mem_support_iff.1 hk))) hm)
  | zero => simp
  | add m n _ _ hm hn => simpa [smul_add] using Submodule.add_mem _ hm hn
  | smul a m _ hm => simpa [smul_comm p a m] using ((ℳ (i + j)).baseChange A).smul_mem a hm

end BaseChange

/-- Finite presentation of a localization does not depend on the model. -/
private theorem finitePresentation_localizedModule
    {P A M N : Type*} [CommRing P] [CommRing A] [Algebra P A]
    [AddCommGroup M] [Module P M] [AddCommGroup N] [Module P N]
    [Module A N] [IsScalarTower P A N]
    (U : Submonoid P) [IsLocalization U A]
    (f : M →ₗ[P] N) [IsLocalizedModule U f] [Module.FinitePresentation A N] :
    Module.FinitePresentation (Localization U) (LocalizedModule U M) := by
  let e := IsLocalization.algEquiv U (Localization U) A
  let : Algebra (Localization U) A := e.toRingHom.toAlgebra
  let : Module (Localization U) N := Module.compHom N e.toRingHom
  have : IsScalarTower (Localization U) A N := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  have : IsScalarTower P (Localization U) N := IsScalarTower.of_algebraMap_smul (fun r m ↦ by
    change e (algebraMap P (Localization U) r) • m = r • m
    rw [e.commutes, algebraMap_smul])
  have : Module.FinitePresentation (Localization U) A :=
    Module.FinitePresentation.of_equiv
      (LinearEquiv.ofBijective (Algebra.linearMap (Localization U) A) e.bijective)
  have : Module.FinitePresentation (Localization U) N :=
    Module.FinitePresentation.trans (Localization U) N A
  exact Module.FinitePresentation.of_equiv
    ((IsLocalizedModule.iso U f).extendScalarsOfIsLocalization U (Localization U)).symm

/-- Let `M` be a module over `R[X]`, and let its base change to a localization of `R` be finitely
presented. Then the localization of `M` is finitely presented. -/
private theorem finitePresentation_localizedModule_of_tensorProduct
    {R M : Type*} {σ : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module (MvPolynomial σ R) M]
    [IsScalarTower R (MvPolynomial σ R) M]
    (T : Submonoid R) (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization T Rₛ]
    [Module (MvPolynomial σ Rₛ)
      (Rₛ ⊗[R] M)]
    [IsScalarTower Rₛ (MvPolynomial σ Rₛ)
      (Rₛ ⊗[R] M)]
    [Module.FinitePresentation (MvPolynomial σ Rₛ)
      (Rₛ ⊗[R] M)]
    (hcompat : ∀ (f : MvPolynomial σ R) (m : M),
      (MvPolynomial.map (algebraMap R Rₛ) f) • (1 ⊗ₜ[R] m : Rₛ ⊗[R] M) =
        (1 ⊗ₜ[R] (f • m) : Rₛ ⊗[R] M)) :
    Module.FinitePresentation
      (Localization (Algebra.algebraMapSubmonoid (MvPolynomial σ R) T))
      (LocalizedModule (Algebra.algebraMapSubmonoid (MvPolynomial σ R) T) M) := by
  let P := MvPolynomial σ R
  let Pₚ := MvPolynomial σ Rₛ
  let Mₚ := Rₛ ⊗[R] M
  let : Algebra P Pₚ := MvPolynomial.algebraMvPolynomial
  have hmap : algebraMap P Pₚ = MvPolynomial.map (algebraMap R Rₛ) :=
    MvPolynomial.algebraMap_def
  let : Module P Mₚ := Module.compHom Mₚ (algebraMap P Pₚ)
  have : IsScalarTower P Pₚ Mₚ := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  have : IsScalarTower R P Mₚ := IsScalarTower.of_algebraMap_smul (fun r x ↦ by
    change (algebraMap P Pₚ (MvPolynomial.C r)) • x = r • x
    rw [hmap]
    rw [MvPolynomial.map_C]
    change (algebraMap Rₛ Pₚ (algebraMap R Rₛ r)) • x = r • x
    rw [algebraMap_smul, algebraMap_smul])
  let f : M →ₗ[P] Mₚ :=
    { toFun := fun m ↦ 1 ⊗ₜ[R] m
      map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
      map_smul' := fun r m ↦ by
        change (1 ⊗ₜ[R] (r • m) : Mₚ) = (algebraMap P Pₚ r) • (1 ⊗ₜ[R] m : Mₚ)
        rw [hmap]
        exact (hcompat r m).symm }
  have : IsLocalizedModule T (f.restrictScalars R) :=
    IsLocalization.tensorProduct_isLocalizedModule T Rₛ
  have : IsLocalizedModule (Algebra.algebraMapSubmonoid P T) f :=
    IsLocalizedModule.of_restrictScalars T f
  have : IsLocalization (Algebra.algebraMapSubmonoid P T) Pₚ :=
    MvPolynomial.isLocalization T Rₛ
  exact finitePresentation_localizedModule (A := Pₚ) _ f

/-- A finite graded module over a polynomial ring with variables of positive degrees that is flat
over `R` is finitely presented. -/
private theorem finitePresentation_of_flat_weightedPolynomial
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} [Module (MvPolynomial (Fin n) R) M]
    [IsScalarTower R (MvPolynomial (Fin n) R) M]
    (weight : Fin n → ℤ) (hweight : ∀ i, 0 < weight i)
    (ℳ : ℤ → Submodule R M)
    [SetLike.GradedSMul (MvPolynomial.weightedHomogeneousSubmodule R weight) ℳ]
    [DirectSum.Decomposition ℳ]
    (hprimes : HasFiniteDetectingPrimes R)
    [Module.Finite (MvPolynomial (Fin n) R) M] [Module.Flat R M] :
    Module.FinitePresentation (MvPolynomial (Fin n) R) M := by
  apply Module.finitePresentation_of_flat_of_localized hprimes
  intro p
  let Rp := Localization.AtPrime p.asIdeal
  let := baseChangeModule R M (Fin n) Rp
  have := isScalarTower_baseChangeModule (R := R) (M := M) (σ := Fin n) Rp
  have := finite_baseChangeModule (R := R) (M := M) (σ := Fin n) Rp
  have := gradedSMul_baseChangeModule Rp weight ℳ
  have : Module.FinitePresentation (MvPolynomial (Fin n) (Localization.AtPrime p.asIdeal))
      (Localization.AtPrime p.asIdeal ⊗[R] M) :=
    finitePresentation_of_finite_flat_of_isLocalRing _ n weight hweight _
      (fun d ↦ (ℳ d).baseChange (Localization.AtPrime p.asIdeal))
  exact finitePresentation_localizedModule_of_tensorProduct p.asIdeal.primeCompl
    (Localization.AtPrime p.asIdeal) (baseChangeEnd_map Rp)

/-- The result on graded algebras for a grading by `ℤ`. -/
private theorem finitePresentation_of_intGrading
    {R : Type u} {S : Type v} {M : Type w} [CommRing R] [CommRing S]
    [AddCommGroup M] [Algebra R S] [Module S M] [Module R M] [IsScalarTower R S M]
    (𝒜 : ℤ → Submodule R S) [GradedAlgebra 𝒜]
    (hnonnegative : ∀ d < 0, 𝒜 d = ⊥)
    (ℳ : ℤ → Submodule R M) [SetLike.GradedSMul 𝒜 ℳ] [DirectSum.Decomposition ℳ]
    [Algebra.FiniteType R S] [Module.Finite R (𝒜 0)]
    (hprimes : HasFiniteDetectingPrimes R) :
    (Module.Flat R S → Algebra.FinitePresentation R S) ∧
      (Module.Flat R M → Module.Finite S M → Module.FinitePresentation S M) := by
  obtain ⟨n, weight, φ, hweight, hgraded, hfinite⟩ :=
    exists_finite_weightedPolynomial 𝒜 hnonnegative
  let P := MvPolynomial (Fin n) R
  let : Algebra P S := φ.toRingHom.toAlgebra
  have : IsScalarTower R P S := IsScalarTower.of_algebraMap_eq (fun r ↦ (φ.commutes r).symm)
  have : Module.Finite P S := hfinite
  constructor
  · intro hflat
    have := hflat
    have : SetLike.GradedSMul (MvPolynomial.weightedHomogeneousSubmodule R weight) 𝒜 :=
      ⟨fun _ _ _ _ hp hs ↦ SetLike.mul_mem_graded (hgraded _ _ hp) hs⟩
    have : Module.FinitePresentation P S :=
      finitePresentation_of_flat_weightedPolynomial weight hweight 𝒜 hprimes
    exact Algebra.FinitePresentation.trans R P S
  · intro hflat hfiniteM
    have := hflat
    have := hfiniteM
    let : Module P M := Module.compHom M φ.toRingHom
    have : IsScalarTower P S M := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
    have : IsScalarTower R P M := IsScalarTower.of_algebraMap_smul (fun r m ↦ by
      change φ (algebraMap R P r) • m = r • m
      rw [φ.commutes, algebraMap_smul])
    have : Module.Finite P M := Module.Finite.trans (R := P) S M
    have : SetLike.GradedSMul (MvPolynomial.weightedHomogeneousSubmodule R weight) ℳ :=
      ⟨fun {i j p m} hp hm ↦ show φ p • m ∈ ℳ (i + j) from
        SetLike.GradedSMul.smul_mem (A := 𝒜) (B := ℳ) (hgraded i p hp) hm⟩
    have : Module.FinitePresentation P M :=
      finitePresentation_of_flat_weightedPolynomial weight hweight ℳ hprimes
    exact finitePresentation_of_restrictScalars_of_finite (P := P)

section IntGrading

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (𝒜 : ℕ → Submodule R S)

/-- A grading by `ℕ` as one by `ℤ`, with zero in negative degrees. -/
private def intGrading (d : ℤ) : Submodule R S := if 0 ≤ d then 𝒜 d.toNat else ⊥

private theorem intGrading_natCast (n : ℕ) : intGrading 𝒜 n = 𝒜 n := by simp [intGrading]

private theorem intGrading_of_neg {d : ℤ} (hd : d < 0) : intGrading 𝒜 d = ⊥ := by
  simp [intGrading, not_le.2 hd]

/-- The grading by `ℤ` decomposes the algebra. -/
private theorem isInternal_intGrading [GradedAlgebra 𝒜] : DirectSum.IsInternal (intGrading 𝒜) := by
  have hi := (DirectSum.Decomposition.isInternal 𝒜).submodule_iSupIndep
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun d ↦ ?_) (top_unique ?_)
  · obtain ⟨n, rfl⟩ | hd := (le_or_gt 0 d).imp_left Int.eq_ofNat_of_zero_le
    · rw [intGrading_natCast]
      refine (hi n).mono_right (iSup₂_le fun e he ↦ ?_)
      obtain ⟨m, rfl⟩ | he' := (le_or_gt 0 e).imp_left Int.eq_ofNat_of_zero_le
      · rw [intGrading_natCast]
        exact le_iSup_of_le m (le_iSup_of_le (by lia) le_rfl)
      · simp [intGrading_of_neg 𝒜 he']
    · simp [intGrading_of_neg 𝒜 hd]
  · rw [← (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top]
    exact iSup_le fun n ↦ (intGrading_natCast 𝒜 n).ge.trans (le_iSup (intGrading 𝒜) (n : ℤ))

/-- The grading by `ℤ` is compatible with an action on a graded module. -/
private theorem gradedSMul_intGrading {M : Type*} [AddCommGroup M] [Module S M] [Module R M]
    (ℳ : ℤ → Submodule R M) [SetLike.GradedSMul 𝒜 ℳ] :
    SetLike.GradedSMul (intGrading 𝒜) ℳ := by
  refine ⟨fun {i j a m} ha hm ↦ ?_⟩
  obtain ⟨n, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
  · rw [intGrading_natCast] at ha
    exact SetLike.GradedSMul.smul_mem (A := 𝒜) (B := ℳ) ha hm
  · rw [intGrading_of_neg 𝒜 hi, Submodule.mem_bot] at ha
    simp [ha]

private theorem gradedMonoid_intGrading [GradedAlgebra 𝒜] :
    SetLike.GradedMonoid (intGrading 𝒜) where
  one_mem := (intGrading_natCast 𝒜 0).ge (SetLike.one_mem_graded 𝒜)
  mul_mem i j a b ha hb := by
    obtain ⟨n, rfl⟩ | hi := (le_or_gt 0 i).imp_left Int.eq_ofNat_of_zero_le
    · obtain ⟨m, rfl⟩ | hj := (le_or_gt 0 j).imp_left Int.eq_ofNat_of_zero_le
      · rw [intGrading_natCast] at ha hb
        exact (intGrading_natCast 𝒜 (n + m)).ge (SetLike.mul_mem_graded ha hb)
      · rw [intGrading_of_neg 𝒜 hj, Submodule.mem_bot] at hb
        simp [hb]
    · rw [intGrading_of_neg 𝒜 hi, Submodule.mem_bot] at ha
      simp [ha]

end IntGrading

/-- Let `S` be an `R`-algebra of finite type, graded in degrees `≥ 0`, with a part of degree zero
that is finite over `R`, and let finitely many localizations of `R` detect its elements. If `S` is
flat, it is finitely presented, and a finite graded `S`-module that is flat over `R` is finitely
presented. -/
@[stacks 053D, ega "IV 11.2.9.4" "Module clause"]
theorem finitePresentation_of_flat_of_finiteType_of_finite_degreeZero
    {R : Type u} {S : Type v} {M : Type w} [CommRing R] [CommRing S]
    [AddCommGroup M] [Algebra R S] [Module S M] [Module R M] [IsScalarTower R S M]
    (𝒜 : ℕ → Submodule R S) [GradedAlgebra 𝒜]
    (ℳ : ℤ → Submodule R M) [SetLike.GradedSMul 𝒜 ℳ] [DirectSum.Decomposition ℳ]
    [Algebra.FiniteType R S] [Module.Finite R (𝒜 0)]
    (hprimes : HasFiniteDetectingPrimes R) :
    (Module.Flat R S → Algebra.FinitePresentation R S) ∧
      (Module.Flat R M → Module.Finite S M → Module.FinitePresentation S M) := by
  classical
  let : DirectSum.Decomposition (intGrading 𝒜) := (isInternal_intGrading 𝒜).chooseDecomposition
  have := gradedMonoid_intGrading 𝒜
  let : GradedAlgebra (intGrading 𝒜) := { }
  have : Module.Finite R (intGrading 𝒜 0) := intGrading_natCast 𝒜 0 ▸ ‹Module.Finite R (𝒜 0)›
  have := gradedSMul_intGrading 𝒜 ℳ
  exact finitePresentation_of_intGrading (intGrading 𝒜) (fun _ ↦ intGrading_of_neg 𝒜) ℳ hprimes

/-! ### Algebras over valuation rings -/

section ValuationRing

open Polynomial ReesGrad

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
  (gens : Finset B)

/-- The map `X ↦ 1` from the Rees algebra to `B`. -/
private noncomputable def reesDehom : reesS A B gens →ₐ[A] B where
  toRingHom := (Polynomial.evalRingHom 1).comp (ReesGrad.reesPi A B gens)
  commutes' r := by
    change ((algebraMap A (reesS A B gens) r : A × B[X]).2).eval 1 = _
    change (Polynomial.C (algebraMap A B r)).eval 1 = _
    simp

/-- The map `reesDehom` is the evaluation at `1`. -/
private theorem reesDehom_apply (s : reesS A B gens) :
    reesDehom gens s = (s : A × B[X]).2.eval 1 := rfl

/-- The map `reesDehom` is surjective if the chosen elements generate `B`. -/
private theorem reesDehom_surjective (hgens : Algebra.adjoin A (gens : Set B) = ⊤) :
    Function.Surjective (reesDehom (A := A) gens) := by
  intro c
  obtain ⟨d, hd⟩ := ReesGrad.exists_homog_mem A B gens hgens c
  exact ⟨⟨_, hd⟩, by simp [reesDehom_apply]⟩

/-- The powers of `f` have no part of degree zero. -/
private theorem reesFS_pow_fst (k : ℕ) (hk : k ≠ 0) :
    ((reesFS A B gens ^ k : reesS A B gens) : A × B[X]).1 = 0 := by
  rw [SubmonoidClass.coe_pow]
  change ((reesF A B) ^ k).1 = 0
  unfold reesF
  rw [Prod.pow_def]
  exact zero_pow hk

/-- The element `x - 1` divides `1 - x ^ n`. -/
private theorem dvd_one_sub_pow {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    x - 1 ∣ 1 - x ^ n := by
  have h := sub_one_dvd_pow_sub_one x n
  rwa [← dvd_neg, neg_sub] at h

/-- If `y` is the sum of the `p_n` and `∑ f ^ (K - n) p_n = 0`, then `y` is a multiple of `f - 1`.
-/
private theorem mem_span_smul_top_of_sum {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    (f : S) (K : ℕ) (p : ℕ → N) (y : N) (hsum : y = ∑ n ∈ Finset.range (K + 1), p n)
    (htop : ∑ n ∈ Finset.range (K + 1), f ^ (K - n) • p n = 0) :
    y ∈ Ideal.span {f - 1} • (⊤ : Submodule S N) := by
  have : y = ∑ n ∈ Finset.range (K + 1), (1 - f ^ (K - n)) • p n := by
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib, htop, sub_zero]
    exact hsum
  rw [this]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  obtain ⟨c, hc⟩ := dvd_one_sub_pow f (K - n)
  rw [hc, mul_smul]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial

/-- The part of degree `d` of an element of the Rees algebra. -/
private noncomputable def reesPiece (s : reesS A B gens) (d : ℕ) : reesS A B gens :=
  ⟨pcomp A B d s, ReesGrad.pcomp_mem_reesS A B gens d s s.2⟩

/-- In degree `K` the part of degree `d ≤ K` becomes the coefficient times `X ^ K`. -/
private theorem reesPiece_mul_pow_snd (s : reesS A B gens) {d K : ℕ} (hd : d ≤ K) :
    ((reesPiece gens s d * reesFS A B gens ^ (K - d) : reesS A B gens) : A × B[X]).2 =
      C ((s : A × B[X]).2.coeff d) * X ^ K := by
  rw [Subalgebra.coe_mul, Prod.snd_mul, ReesGrad.reesFS_pow_coe_snd]
  change (pcomp A B d s).2 * X ^ (K - d) = _
  unfold pcomp
  split_ifs with h0
  · subst h0
    simp
  · rw [mul_assoc, ← pow_add]
    congr 2
    lia

/-- If `X ↦ 1` maps `s` to zero, the sum of its parts, all moved to degree `K`, is zero. -/
private theorem sum_reesPiece_mul_pow (s : reesS A B gens) (hs : reesDehom gens s = 0) {K : ℕ}
    (hK : (s : A × B[X]).2.natDegree < K) :
    ∑ d ∈ Finset.range (K + 1), reesPiece gens s d * reesFS A B gens ^ (K - d) = 0 := by
  refine Subtype.ext ((AddSubmonoidClass.coe_finsetSum _ _).trans (Prod.ext ?_ ?_))
  · rw [Prod.fst_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [Subalgebra.coe_mul, Prod.fst_mul]
    by_cases hdK : d = K
    · subst hdK
      change (pcomp A B _ s).1 * _ = 0
      rw [ReesGrad.pcomp_fst, ite_eq_right (by lia), zero_mul]
    · rw [reesFS_pow_fst gens _ (by rw [Finset.mem_range] at hd; lia), mul_zero]
  · have h : ∑ d ∈ Finset.range (K + 1), (s : A × B[X]).2.coeff d = reesDehom gens s := by
      rw [reesDehom_apply, eval_eq_sum_range' (n := K + 1) (by lia)]
      simp
    rw [Prod.snd_sum, Finset.sum_congr rfl fun d hd ↦
      reesPiece_mul_pow_snd gens s (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)),
      ← Finset.sum_mul, ← map_sum, h, hs]
    simp

/-- The kernel of `X ↦ 1` is generated by `f - 1`. -/
private theorem ker_reesDehom :
    RingHom.ker (reesDehom gens).toRingHom = Ideal.span {reesFS A B gens - 1} := by
  refine le_antisymm (fun s hs ↦ ?_) (Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_))
  · set K := (s : A × B[X]).2.natDegree + 1 with hK
    have hsum : s = ∑ d ∈ Finset.range (K + 1), reesPiece gens s d :=
      Subtype.ext <| .symm <| (AddSubmonoidClass.coe_finsetSum _ _).trans
        (ReesGrad.sum_pcomp_eq A B K s (by lia))
    simpa using mem_span_smul_top_of_sum (reesFS A B gens) K (reesPiece gens s) s hsum (by
      simpa only [smul_eq_mul, mul_comm] using sum_reesPiece_mul_pow gens s hs (by lia))
  · change reesDehom gens _ = 0
    rw [map_sub, map_one, reesDehom_apply]
    change (reesF A B).2.eval 1 - 1 = 0
    simp [reesF]

/-- The part of degree zero of the Rees algebra is finite. -/
private theorem finite_reesGrading_zero :
    Module.Finite A (reesGrading A B gens 0) := by
  have h1 : (1 : reesS A B gens) ∈ reesGrading A B gens 0 :=
    ReesGrad.one_mem_reesGrading A B gens
  let g : A →ₗ[A] reesGrading A B gens 0 := LinearMap.toSpanSingleton A _ ⟨1, h1⟩
  refine Module.Finite.of_surjective g ?_
  rintro ⟨x, hx⟩
  have hx' : x ∈ (Set.range (algebraMap A (reesS A B gens))) := by
    rw [reesS_algebraMap_range]; exact hx
  obtain ⟨r, rfl⟩ := hx'
  exact ⟨r, Subtype.ext (by simp [g, Algebra.algebraMap_eq_smul_one])⟩

/-- The Rees algebra is of finite type. -/
private theorem finiteType_reesS : Algebra.FiniteType A (reesS A B gens) := by
  obtain ⟨gs, -, hgs⟩ := exists_finset_adjoin_reesGrading_one_eq_top A B gens
  exact ⟨⟨gs, hgs⟩⟩

variable {M : Type w} [AddCommGroup M] [Module B M]

/-- The sum of values is linear over the evaluation at `1`. -/
private theorem reesValSum_poly_smul (p : B[X]) (y : reesN B M) :
    reesValSum B M (p • y) = p.eval 1 • reesValSum B M y := by
  induction p using Polynomial.induction_on' generalizing y with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, eval_add, add_smul]
  | monomial n b =>
    let F₁ : reesN B M →+ M :=
      (reesValSum B M).comp (DistribSMul.toAddMonoidHom (reesN B M) (monomial n b))
    let F₂ : reesN B M →+ M :=
      (DistribSMul.toAddMonoidHom M ((monomial n b).eval 1)).comp (reesValSum B M)
    refine DFunLike.congr_fun (show F₁ = F₂ from Finsupp.addHom_ext fun k m ↦ ?_) y
    change reesValSum B M (reesActHom B M (monomial n b) (Finsupp.single k m)) =
      (monomial n b).eval 1 • reesValSum B M (Finsupp.single k m)
    rw [← C_mul_X_pow_eq_monomial, reesActHom_C_mul_X_pow_single, reesValSum_single,
      reesValSum_single]
    simp

/-- Constant polynomials act through `B`. -/
private theorem C_smul_reesN (b : B) (y : reesN B M) :
    (C b : B[X]) • y = b • y := by
  change reesActHom B M (C b) y = _
  rw [reesActHom, Polynomial.aeval_C, Module.algebraMap_end_apply]

section FiniteModule

variable [Module.Finite B M]

/-- The sum of values as a map on the Rees module, linear over `reesDehom`. -/
private noncomputable def reesNfinReadOff :
    reesNfin A B M gens →ₛₗ[(reesDehom (A := A) gens).toRingHom] M where
  toFun y := reesValSum B M y.1
  map_add' x y := map_add _ _ _
  map_smul' s y := by
    exact (congrArg (reesValSum B M) (reesN_smul_def A B M gens s y.1)).trans
      (reesValSum_poly_smul _ _)

/-- The map `reesNfinReadOff` is surjective if the chosen elements generate `B`. -/
private theorem reesNfinReadOff_surjective (hgens : Algebra.adjoin A (gens : Set B) = ⊤) :
    Function.Surjective (reesNfinReadOff (A := A) (M := M) gens) := by
  obtain ⟨ga⟩ := reesGrading_gradedAlgebra A B gens
  intro m
  obtain ⟨D, hD⟩ := exists_single_mem_reesNfin A B M gens hgens m
  exact ⟨⟨_, hD⟩, reesValSum_single B M D m⟩

/-- Multiples of `f - 1` have the sum of values zero. -/
private theorem reesFS_sub_one_smul_mem (y : reesNfin A B M gens) :
    reesValSum B M ((reesFS A B gens - 1) • y : reesNfin A B M gens).1 = 0 := by
  change reesValSum B M ((reesFS A B gens - 1) • (y : reesN B M)) = 0
  rw [sub_smul, one_smul, map_sub, reesValSum_f_smul, sub_self]

omit [Module B M] [Module.Finite B M] in
/-- The sum of the values of an element of the Rees module, over a range that has its support. -/
private theorem reesValSum_eq_sum_range (g : ℕ →₀ M) {K : ℕ}
    (hK : g.support ⊆ Finset.range (K + 1)) :
    reesValSum B M g = ∑ n ∈ Finset.range (K + 1), g n := by
  change (Finsupp.liftAddHom (fun _ : ℕ ↦ AddMonoidHom.id M)) g = _
  rw [Finsupp.liftAddHom_apply]
  exact Finsupp.sum_of_support_subset _ hK _ (by simp)

/-- An element of the Rees module with sum of values zero is a multiple of `f - 1`. -/
private theorem mem_span_of_readOff_eq_zero (y : reesNfin A B M gens)
    (hy : reesValSum B M y.1 = 0) :
    y ∈ (Ideal.span {reesFS A B gens - 1}) • (⊤ : Submodule (reesS A B gens) _) := by
  obtain ⟨g, hg⟩ := y
  let g' : ℕ →₀ M := g
  let K := g'.support.sup id
  let comp : ℕ → reesNfin A B M gens := fun n ↦
    ⟨reesComp B M n g, reesNfin_homogeneous A B M gens hg n⟩
  have hcomp (n : ℕ) : ((comp n : reesNfin A B M gens) : reesN B M) =
      Finsupp.single n (g' n) := rfl
  have hsupp : g'.support ⊆ Finset.range (K + 1) := fun n hn ↦
    Finset.mem_range_succ_iff.2 (Finset.le_sup (f := id) hn)
  refine mem_span_smul_top_of_sum (reesFS A B gens) K comp _
    (Subtype.ext <| .symm <| (AddSubmonoidClass.coe_finsetSum _ _).trans ?_)
    (Subtype.ext <| (AddSubmonoidClass.coe_finsetSum _ _).trans ?_)
  · change ∑ n ∈ Finset.range (K + 1), Finsupp.single n (g' n) = g'
    conv_rhs => rw [← Finsupp.sum_single g']
    exact (Finsupp.sum_of_support_subset _ hsupp _ (by simp)).symm
  · have h (n) (hn : n ∈ Finset.range (K + 1)) :
        ((reesFS A B gens ^ (K - n) • comp n : reesNfin A B M gens) : reesN B M) =
          Finsupp.single K (g' n) := by
      change (reesFS A B gens ^ (K - n)) • ((comp n : reesNfin A B M gens) : reesN B M) = _
      rw [reesFS_pow_smul_single A B M gens (K - n) n _ _ (hcomp n)]
      congr 1
      have := Finset.mem_range_succ_iff.1 hn
      lia
    rw [Finset.sum_congr rfl h]
    change ∑ n ∈ Finset.range (K + 1), Finsupp.single K (g' n) = (0 : ℕ →₀ M)
    rw [← Finsupp.single_finsetSum, ← reesValSum_eq_sum_range (B := B) g' hsupp]
    exact (congrArg (Finsupp.single K) hy).trans (Finsupp.single_zero K)

end FiniteModule

section Assembly

variable [IsDomain A] [ValuationRing A] [Module A M] [IsScalarTower A B M] [Module.Finite B M]

/-- The Rees algebra of a flat algebra is finitely presented. -/
private theorem reesS_finitePresentation [Module.Flat A B] :
    Algebra.FinitePresentation A (reesS A B gens) := by
  classical
  obtain ⟨ga⟩ := reesGrading_gradedAlgebra A B gens
  let := ga
  have : Algebra.FiniteType A (reesS A B gens) := finiteType_reesS gens
  have : Module.Finite A (reesGrading A B gens 0) := finite_reesGrading_zero gens
  have : Module.IsTorsionFree A B := Module.Flat.isTorsionFree
  have : Module.IsTorsionFree A (reesS A B gens) := inferInstance
  let 𝒜 := reesGrading A B gens
  let : DirectSum.Decomposition (intGrading 𝒜) := (isInternal_intGrading 𝒜).chooseDecomposition
  have : SetLike.GradedSMul 𝒜 (intGrading 𝒜) := ⟨fun {n _ _ _} ha hm ↦
    (gradedMonoid_intGrading 𝒜).mul_mem ((intGrading_natCast 𝒜 n).ge ha) hm⟩
  exact (finitePresentation_of_flat_of_finiteType_of_finite_degreeZero 𝒜 (intGrading 𝒜)
    (HasFiniteDetectingPrimes.of_isDomain A)).1 Module.Flat.of_isTorsionFree_of_valuationRing

omit [IsDomain A] [ValuationRing A] in
/-- The Rees module of a torsion-free module is torsion-free. -/
private theorem isTorsionFree_reesNfin [Module.IsTorsionFree A M] :
    letI : Module A (reesNfin A B M gens) := Module.compHom _ (algebraMap A (reesS A B gens))
    Module.IsTorsionFree A (reesNfin A B M gens) := by
  let : Module A (reesNfin A B M gens) := Module.compHom _ (algebraMap A (reesS A B gens))
  refine Function.Injective.moduleIsTorsionFree (N := ℕ →₀ M)
    (fun y ↦ (y : reesN B M)) Subtype.val_injective fun a y ↦ ?_
  change ((algebraMap A (reesS A B gens) a) • (y : reesN B M) : ℕ →₀ M) = _
  rw [reesN_smul_def]
  change ((C (algebraMap A B a) : B[X]) • (y : reesN B M) : ℕ →₀ M) = _
  rw [C_smul_reesN]
  exact Finsupp.ext fun n ↦ algebraMap_smul B a ((show ℕ →₀ M from y.1) n)

/-- The Rees module of a flat module is finitely presented. -/
private theorem reesNfin_finitePresentation [Module.Flat A M] :
    Module.FinitePresentation (reesS A B gens) (reesNfin A B M gens) := by
  classical
  obtain ⟨ga⟩ := reesGrading_gradedAlgebra A B gens
  let := ga
  have : Algebra.FiniteType A (reesS A B gens) := finiteType_reesS gens
  have : Module.Finite A (reesGrading A B gens 0) := finite_reesGrading_zero gens
  let : Module A (reesNfin A B M gens) := Module.compHom _ (algebraMap A (reesS A B gens))
  have : IsScalarTower A (reesS A B gens) (reesNfin A B M gens) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hA0 (a : A) : algebraMap A (reesS A B gens) a ∈ reesGrading A B gens 0 := by
    rw [← SetLike.mem_coe, ← reesS_algebraMap_range]; exact ⟨a, rfl⟩
  let ℳ : ℤ → Submodule A (reesNfin A B M gens) := fun n ↦
    { toAddSubmonoid := (reesBfin A B M gens n).toAddSubmonoid
      smul_mem' := fun a x hx ↦ by
        have := (reesBfin_gradedSMul A B M gens).smul_mem (hA0 a) hx
        simpa [natVAdd_eq] using this }
  have : SetLike.GradedSMul (reesGrading A B gens) ℳ :=
    ⟨fun {_ _ _ _} ha hb ↦ (reesBfin_gradedSMul A B M gens).smul_mem ha hb⟩
  let dec := reesFinDecomposition A B M gens
  let : DirectSum.Decomposition ℳ :=
    { decompose' := dec.decompose'
      left_inv := dec.left_inv
      right_inv := dec.right_inv }
  have : Module.Finite (reesS A B gens) (reesNfin A B M gens) := reesNfin_finite A B M gens
  have : Module.IsTorsionFree A M := Module.Flat.isTorsionFree
  have := isTorsionFree_reesNfin (A := A) (B := B) (M := M) gens
  exact (finitePresentation_of_flat_of_finiteType_of_finite_degreeZero
    (M := reesNfin A B M gens)
    (reesGrading A B gens) ℳ (HasFiniteDetectingPrimes.of_isDomain A)).2
    (Module.Flat.of_isTorsionFree_of_valuationRing (A := A) (X := reesNfin A B M gens))
    inferInstance

end Assembly

/-- The kernel of the map from the Rees module to `M` is finitely generated. -/
private theorem fg_ker_reesNfinReadOff [Module.Finite B M] :
    letI : Algebra (reesS A B gens) B := (reesDehom (A := A) gens).toRingHom.toAlgebra
    letI : Module (reesS A B gens) M := Module.compHom M (algebraMap (reesS A B gens) B)
    (LinearMap.ker ({ __ := reesNfinReadOff (A := A) (M := M) gens
                      map_smul' := (reesNfinReadOff gens).map_smulₛₗ } :
      reesNfin A B M gens →ₗ[reesS A B gens] M)).FG := by
  let : Algebra (reesS A B gens) B := (reesDehom (A := A) gens).toRingHom.toAlgebra
  let : Module (reesS A B gens) M := Module.compHom M (algebraMap (reesS A B gens) B)
  let l : reesNfin A B M gens →ₗ[reesS A B gens] M :=
    { __ := reesNfinReadOff gens
      map_smul' := (reesNfinReadOff gens).map_smulₛₗ }
  have h : LinearMap.ker l =
      Ideal.span {reesFS A B gens - 1} • (⊤ : Submodule (reesS A B gens) _) := by
    refine le_antisymm (fun y hy ↦ mem_span_of_readOff_eq_zero gens y hy) ?_
    refine Submodule.smul_le.2 fun r hr y _ ↦ ?_
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
    have h0 : l ((reesFS A B gens - 1) • y) = 0 := reesFS_sub_one_smul_mem gens y
    rw [LinearMap.mem_ker, mul_smul, map_smul, h0, smul_zero]
  change (LinearMap.ker l).FG
  rw [h]
  have := reesNfin_finite A B M gens
  exact Submodule.FG.smul ⟨{reesFS A B gens - 1}, by simp⟩ (Module.finite_def.1 inferInstance)

/-- Let `A` be a valuation ring and `B` an `A`-algebra of finite type. If `B` is flat, it is
finitely presented, and a finite `B`-module that is flat over `A` is finitely presented. -/
@[stacks 053E]
theorem finitePresentation_of_flat_of_finiteType_of_valuationRing
    {A : Type u} {B : Type v} {M : Type w} [CommRing A] [IsDomain A] [ValuationRing A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] [AddCommGroup M] [Module B M]
    [Module A M] [IsScalarTower A B M] :
    (Module.Flat A B → Algebra.FinitePresentation A B) ∧
      (Module.Flat A M → Module.Finite B M → Module.FinitePresentation B M) := by
  obtain ⟨gens, hgens⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A B).FG)
  refine ⟨fun hB ↦ ?_, fun hM hMfin ↦ ?_⟩
  · have := reesS_finitePresentation (A := A) gens
    refine Algebra.FinitePresentation.of_surjective (reesDehom_surjective gens hgens) ?_
    rw [ker_reesDehom]
    exact ⟨{reesFS A B gens - 1}, by simp⟩
  · have := reesNfin_finitePresentation (A := A) (M := M) gens
    let : Algebra (reesS A B gens) B := (reesDehom (A := A) gens).toRingHom.toAlgebra
    let : Module (reesS A B gens) M := Module.compHom M (algebraMap (reesS A B gens) B)
    have : IsScalarTower (reesS A B gens) B M := ⟨fun s b m ↦ mul_smul (reesDehom gens s) b m⟩
    have : Module.FinitePresentation (reesS A B gens) M := Module.finitePresentation_of_surjective _
      (reesNfinReadOff_surjective gens hgens) (fg_ker_reesNfinReadOff gens)
    have : Module.Finite (reesS A B gens) B :=
      RingHom.Finite.of_surjective _ (reesDehom_surjective (A := A) gens hgens)
    exact finitePresentation_of_restrictScalars_of_finite (P := reesS A B gens)

/-- Let `N` be a finite module over a valuation ring `A` and an `A`-algebra `B₀` of finite type,
inside a module A finite `B`-module is the localization of a finite `B₀`-submodule. -/
private theorem exists_finite_submodule_isLocalizedModule {B₀ B M : Type*} [CommRing B₀]
    [CommRing B]
    [Algebra B₀ B] (S : Submonoid B₀) [IsLocalization S B] [AddCommGroup M] [Module B M]
    [Module B₀ M] [IsScalarTower B₀ B M] [Module.Finite B M] :
    ∃ N : Submodule B₀ M, Module.Finite B₀ N ∧ IsLocalizedModule S N.subtype := by
  have : IsLocalizedModule S (LinearMap.id : M →ₗ[B₀] M) := isLocalizedModule_id (R := B₀) S M B
  obtain ⟨M₀, _, _, φ, _, _, -⟩ :=
    Module.exists_finite_isLocalizedModule_comp S B (LinearMap.id : M →ₗ[B₀] M)
  refine ⟨LinearMap.range φ, Module.Finite.range φ, ?_, fun m ↦ ?_, fun h ↦ ?_⟩
  · exact IsLocalizedModule.map_units (LinearMap.id : M →ₗ[B₀] M)
  · obtain ⟨⟨m₀, s⟩, hm₀⟩ := IsLocalizedModule.surj S (LinearMap.id ∘ₗ φ) m
    exact ⟨(⟨φ m₀, ⟨m₀, rfl⟩⟩, s), by simpa using hm₀⟩
  · exact ⟨1, by simpa using Subtype.ext h⟩

/-- Let `A` be a valuation ring and `B` an `A`-algebra essentially of finite type. If `B` is flat,
it is essentially of finite presentation, and a finite `B`-module that is flat over `A` is finitely
presented. -/
@[stacks 0GSE]
theorem essentiallyOfFinitePresentation_and_finitePresentation_of_flat_of_valuationRing
    {A : Type u} {B : Type v} {M : Type w} [CommRing A] [IsDomain A] [ValuationRing A]
    [CommRing B] [Algebra A B] [Algebra.EssFiniteType A B] [AddCommGroup M] [Module B M]
    [Module A M] [IsScalarTower A B M] :
    (Module.Flat A B → (algebraMap A B).EssentiallyOfFinitePresentation) ∧
      (Module.Flat A M → Module.Finite B M → Module.FinitePresentation B M) := by
  classical
  obtain ⟨B₀, S, hB₀ft, hB₀loc⟩ :=
    (Algebra.essFiniteType_iff_exists_subalgebra A B).mp inferInstance
  let : Algebra.FiniteType A B₀ := hB₀ft
  let : IsLocalization S B := hB₀loc
  constructor
  · intro hflat
    let : Module.Flat A B := hflat
    have : Module.IsTorsionFree A B := Module.Flat.isTorsionFree
    have : Module.Flat A B₀ := Module.Flat.of_isTorsionFree_of_valuationRing
    have : Algebra.FinitePresentation A B₀ :=
      (finitePresentation_of_flat_of_finiteType_of_valuationRing
        (A := A) (B := B₀) (M := B₀)).1 inferInstance
    rw [RingHom.EssentiallyOfFinitePresentation, toAlgebra_algebraMap]
    exact Algebra.FinitePresentation.exists_isLocalization_of_isLocalization (R := A) (T := B) B₀ S
  · intro _ _
    let : Module.IsTorsionFree A M := Module.Flat.isTorsionFree
    obtain ⟨N, _, hN⟩ := exists_finite_submodule_isLocalizedModule (B := B) (M := M) S
    have : Module.Flat A N := Module.Flat.of_isTorsionFree_of_valuationRing
    have : Module.FinitePresentation B₀ N :=
      (finitePresentation_of_flat_of_finiteType_of_valuationRing
        (A := A) (B := B₀) (M := N)).2 inferInstance inferInstance
    exact FinitePresentation.of_isBaseChange N.subtype
      ((isLocalizedModule_iff_isBaseChange S B N.subtype).1 hN)

end ValuationRing

