/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/StrictHenselization/QuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic

/-!
# Localizations are ind-étale

## Main results

* `CommAlgCat.ind_etale_atPrime`: the localization of a ring at a prime is a filtered colimit of
  étale algebras.
* `IsSepClosed.of_ringEquiv`: a field isomorphic to a separably closed field is separably closed.
-/

@[expose] public section

universe u

/-- A field isomorphic to a separably closed field is separably closed. -/
theorem IsSepClosed.of_ringEquiv {M N : Type*} [Field M] [Field N] [IsSepClosed M]
    (e : N ≃+* M) : IsSepClosed N := by
  refine IsSepClosed.of_exists_root N fun p _ hirr hsep ↦ ?_
  have hdeg : (p.map (e : N →+* M)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective e.injective]
    exact fun h ↦ hirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr h)
  obtain ⟨y, hy⟩ := IsSepClosed.exists_root (p.map (e : N →+* M)) hdeg hsep.map
  have key : ∀ x : N, (p.map (e : N →+* M)).eval (e x) = e (p.eval x) := fun x ↦ by
    simpa [Polynomial.eval_map] using Polynomial.eval₂_at_apply (p := p) (e : N →+* M) x
  have h := key (e.symm y)
  rw [e.apply_symm_apply] at h
  exact ⟨e.symm y, (map_eq_zero_iff e e.injective).mp (h.symm.trans hy)⟩

/-- A map from a polynomial ring in finitely many variables to a localization `B` of `A` at `𝔭`
factors through `A[1/d]` for some `d ∉ 𝔭`. -/
private lemma exists_away_factorization_mvPolynomial {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (𝔭 : Ideal A) [𝔭.IsPrime] [IsLocalization.AtPrime B 𝔭] {n : ℕ}
    (φ : MvPolynomial (Fin n) A →ₐ[A] B) :
    ∃ d ∈ 𝔭.primeCompl, ∃ (θ : MvPolynomial (Fin n) A →ₐ[A] Localization.Away d)
      (μ : Localization.Away d →ₐ[A] B), μ.comp θ = φ := by
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite 𝔭.primeCompl
    fun i ↦ φ (MvPolynomial.X i)
  choose a ha using h
  refine ⟨d, hd, MvPolynomial.aeval fun i ↦ IsLocalization.mk' _ (a i)
    (⟨d, Submonoid.mem_powers d⟩ : Submonoid.powers d), IsLocalization.Away.liftAlgHom
      (f := Algebra.ofId A B) d (IsLocalization.map_units B ⟨d, hd⟩), ?_⟩
  ext i
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
  exact (IsLocalization.lift_mk'_spec ..).mpr ((ha i).trans (Algebra.smul_def ..))

/-- Let `B` be a localization of `A` at `𝔭` and `d ∉ 𝔭`. An element of `A[1/d]` that vanishes in `B`
is killed by an element outside `𝔭`. -/
private lemma exists_notMem_mul_eq_zero {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (𝔭 : Ideal A) [𝔭.IsPrime] [IsLocalization.AtPrime B 𝔭] {d : A}
    (μ : Localization.Away d →ₐ[A] B) {y : Localization.Away d} (hy : μ y = 0) :
    ∃ t ∈ 𝔭.primeCompl, algebraMap A (Localization.Away d) t * y = 0 := by
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (Submonoid.powers d) y
  have ha : algebraMap A B a = 0 := by
    rw [← μ.commutes, ← has, map_mul, hy, zero_mul]
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff 𝔭.primeCompl B a).mp ha
  refine ⟨t, t.2, (IsLocalization.map_units _ s).mul_left_eq_zero.mp ?_⟩
  rw [mul_assoc, has, ← map_mul, ht, map_zero]

/-- If each element of a finite set is killed by an element of the submonoid `M`, then one element
of `M` kills the whole set. -/
private lemma exists_mem_forall_mul_eq_zero {A C : Type*} [CommRing A] [CommRing C] [Algebra A C]
    (M : Submonoid A) (s : Finset C) (h : ∀ y ∈ s, ∃ t ∈ M, algebraMap A C t * y = 0) :
    ∃ t ∈ M, ∀ y ∈ s, algebraMap A C t * y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem M, by simp⟩
  | insert y s _ IH =>
    obtain ⟨t, ht, hts⟩ := IH fun z hz ↦ h z (Finset.mem_insert_of_mem hz)
    obtain ⟨u, hu, huy⟩ := h y (Finset.mem_insert_self y s)
    refine ⟨t * u, mul_mem ht hu, fun z hz ↦ ?_⟩
    obtain rfl | hz := Finset.mem_insert.mp hz
    · rw [map_mul, mul_assoc, huy, mul_zero]
    · rw [map_mul, mul_right_comm, hts z hz, zero_mul]

/-- A map of `A`-algebras from a finitely presented algebra to a localization `B` of `A` at `𝔭`
factors through `A[1/g]` for some `g ∉ 𝔭`. -/
private lemma exists_away_factorization {A B P : Type*} [CommRing A] [CommRing B] [CommRing P]
    [Algebra A B] [Algebra A P] (𝔭 : Ideal A) [𝔭.IsPrime] [IsLocalization.AtPrime B 𝔭]
    [Algebra.FinitePresentation A P] (φ : P →ₐ[A] B) :
    ∃ g ∈ 𝔭.primeCompl, ∃ (θ : P →ₐ[A] Localization.Away g) (μ : Localization.Away g →ₐ[A] B),
      μ.comp θ = φ := by
  classical
  obtain ⟨n, ψ, hψ, s, hs⟩ := Algebra.FinitePresentation.out (R := A) (A := P)
  obtain ⟨d, hd, χ, μ, hχ⟩ := exists_away_factorization_mvPolynomial 𝔭 (φ.comp ψ)
  obtain ⟨t, ht, hts⟩ := exists_mem_forall_mul_eq_zero 𝔭.primeCompl (s.image χ) fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine exists_notMem_mul_eq_zero 𝔭 μ ((AlgHom.congr_fun hχ x).trans ?_)
    rw [AlgHom.comp_apply, show ψ x = 0 from hs.le (Submodule.subset_span hx), map_zero]
  have hunit : IsUnit (algebraMap A (Localization.Away (d * t)) (d * t)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hunit
  let ν : Localization.Away d →ₐ[A] Localization.Away (d * t) :=
    IsLocalization.Away.liftAlgHom (f := Algebra.ofId A _) d (isUnit_of_mul_isUnit_left hunit)
  let μ' : Localization.Away (d * t) →ₐ[A] B := IsLocalization.Away.liftAlgHom
    (f := Algebra.ofId A B) (d * t) (IsLocalization.map_units B ⟨d * t, mul_mem hd ht⟩)
  have hμ : μ'.comp ν = μ :=
    (IsLocalization.algHom_subsingleton (.powers d)).elim _ _
  -- `t` is a unit in `A[1/(dt)]`, so the relations of `P` hold there
  have hker : RingHom.ker ψ.toRingHom ≤ RingHom.ker (ν.comp χ).toRingHom := by
    rw [← hs, Submodule.span_le]
    intro x hx
    have h := congrArg ν (hts _ (Finset.mem_image_of_mem χ hx))
    rw [map_mul, ν.commutes, map_zero] at h
    exact (isUnit_of_mul_isUnit_right hunit).mul_right_eq_zero.mp h
  let e := Ideal.quotientKerAlgEquivOfSurjective hψ
  refine ⟨d * t, mul_mem hd ht, (Ideal.Quotient.liftₐ _ _ hker).comp e.symm.toAlgHom, μ', ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hψ y
  refine (congrArg (fun z ↦ μ' (Ideal.Quotient.liftₐ _ _ hker z))
    (e.symm_apply_eq (y := Ideal.Quotient.mk _ x).mpr rfl)).trans ?_
  exact (AlgHom.congr_fun hμ (χ x)).trans (AlgHom.congr_fun hχ x)

open CategoryTheory in
/-- The localization of a ring at a prime is a filtered colimit of étale algebras. -/
theorem CommAlgCat.ind_etale_atPrime (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (𝔭 : Ideal A) [𝔭.IsPrime] [IsLocalization.AtPrime B 𝔭] :
    (CommAlgCat.etale.{u} A).ind.{u} (CommAlgCat.of A B) := by
  rw [CommAlgCat.ind_etale_iff_ind_algebraMap, MorphismProperty.ind_iff_ind_underMk,
    CommRingCat.ind_under_iff_exists_factorization _
      (fun (C : Under (CommRingCat.of A)) (h : CommRingCat.etale.underObj C) ↦
        (RingHom.Etale.iff_flat_and_formallyUnramified.mp h).2.2)]
  intro Pu hP f
  let _ : Algebra A Pu.right := (CommRingCat.Hom.hom Pu.hom).toAlgebra
  have hfp : Algebra.FinitePresentation A Pu.right := RingHom.finitePresentation_algebraMap.mp hP
  let φ : Pu.right →ₐ[A] B :=
    { CommRingCat.Hom.hom f.right with
      commutes' := fun r ↦ congrArg (fun h ↦ CommRingCat.Hom.hom h r) (Under.w f) }
  obtain ⟨g, hg, θ, μ, hμθ⟩ := exists_away_factorization 𝔭 φ
  refine ⟨Under.mk (CommRingCat.ofHom (algebraMap A (Localization.Away g))),
    Under.homMk (CommRingCat.ofHom (θ : Pu.right →+* Localization.Away g)) ?_,
    Under.homMk (CommRingCat.ofHom (μ : Localization.Away g →+* B)) ?_, ?_, ?_⟩
  · ext a
    exact θ.commutes a
  · ext a
    exact μ.commutes a
  · ext a
    exact AlgHom.congr_fun hμθ a
  · exact RingHom.etale_algebraMap.mpr
      (Algebra.Etale.of_isLocalizationAway (A := Localization.Away g) g)
