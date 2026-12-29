/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/StrictHenselization/QuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence

@[expose] public section

universe u

/-- **A field isomorphic to a separably closed field is separably closed.** A monic irreducible
separable polynomial is carried to one over the separably closed field, where it has a root. -/
theorem IsSepClosed.of_ringEquiv {M N : Type*} [Field M] [Field N] [IsSepClosed M]
    (e : N ≃+* M) : IsSepClosed N := by
  refine IsSepClosed.of_exists_root N fun p _ hirr hsep => ?_
  have hdeg : (p.map (e : N →+* M)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective e.injective]
    exact fun h => hirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr h)
  obtain ⟨y, hy⟩ := IsSepClosed.exists_root (p.map (e : N →+* M)) hdeg hsep.map
  have key : ∀ x : N, (p.map (e : N →+* M)).eval (e x) = e (p.eval x) := fun x => by
    simpa [Polynomial.eval_map] using Polynomial.eval₂_at_apply (p := p) (e : N →+* M) x
  have h := key (e.symm y)
  rw [e.apply_symm_apply] at h
  exact ⟨e.symm y, (map_eq_zero_iff e e.injective).mp (h.symm.trans hy)⟩

/-- An `A`-algebra map from a finitely presented `A`-algebra to the localization of `A` at a
prime `𝔭` factors through `A` localized away from a single element outside `𝔭`. -/
private theorem exists_away_factorization {A B P : Type u} [CommRing A] [CommRing B] [CommRing P]
    [Algebra A B] [Algebra A P] (𝔭 : Ideal A) [𝔭.IsPrime] [IsLocalization.AtPrime B 𝔭]
    [Algebra.FinitePresentation A P] (φ : P →ₐ[A] B) :
    ∃ (g : A) (_ : g ∈ 𝔭.primeCompl) (θ : P →ₐ[A] Localization.Away g)
      (μ : Localization.Away g →ₐ[A] B), μ.comp θ = φ := by
  classical
  obtain ⟨n, ψ, hψ, sset, hsset⟩ : ∃ (n : ℕ) (ψ : MvPolynomial (Fin n) A →ₐ[A] P),
      Function.Surjective ψ ∧ ∃ sset : Finset (MvPolynomial (Fin n) A),
        Ideal.span (sset : Set (MvPolynomial (Fin n) A)) = RingHom.ker ψ.toRingHom := by
    obtain ⟨n, ψ, h1, sset, hsset⟩ := Algebra.FinitePresentation.out (R := A) (A := P)
    exact ⟨n, ψ, h1, sset, hsset⟩
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite 𝔭.primeCompl
    (fun i : Fin n => φ (ψ (MvPolynomial.X i)))
  have hd' : ∀ i : Fin n, ∃ y : A, algebraMap A B y = (d : A) • φ (ψ (MvPolynomial.X i)) :=
    fun i => hd i
  choose a ha using hd'
  -- the first-stage localization, away from the common denominator `d`
  have hdunit : IsUnit (algebraMap A (Localization.Away (d : A)) (d : A)) :=
    IsLocalization.map_units _ (⟨(d : A), Submonoid.mem_powers _⟩ : Submonoid.powers (d : A))
  set v : Localization.Away (d : A) := ↑hdunit.unit⁻¹
  have hvmul : algebraMap A (Localization.Away (d : A)) (d : A) * v = 1 := hdunit.mul_val_inv
  set θ₀ : MvPolynomial (Fin n) A →ₐ[A] Localization.Away (d : A) :=
    MvPolynomial.aeval fun i => algebraMap A (Localization.Away (d : A)) (a i) * v with hθ₀
  have hlift : ∀ g ∈ 𝔭.primeCompl, ∃ μ : Localization.Away g →ₐ[A] B,
      ∀ x : A, μ (algebraMap A (Localization.Away g) x) = algebraMap A B x := fun g hg =>
    have hunit := (IsLocalization.AtPrime.isUnit_to_map_iff B 𝔭 g).mpr hg
    ⟨IsLocalization.Away.liftAlgHom (f := Algebra.ofId A B) g hunit,
      IsLocalization.Away.lift_eq g hunit⟩
  have hBunit : IsUnit (algebraMap A B (d : A)) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff B 𝔭 (d : A)).mpr d.2
  obtain ⟨μ₀, hμ₀alg⟩ := hlift d d.2
  have hcomp : μ₀.comp θ₀ = φ.comp ψ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hθ₀, MvPolynomial.aeval_X, map_mul, hμ₀alg]
    have hvB : μ₀ v = ↑hBunit.unit⁻¹ := by
      refine hBunit.mul_left_cancel ?_
      rw [hBunit.mul_val_inv, ← hμ₀alg (d : A), ← map_mul, hvmul, map_one]
    rw [hvB, ha i, Algebra.smul_def, mul_right_comm,
      show (algebraMap A B) (d : A) * ↑hBunit.unit⁻¹ = 1 from hBunit.mul_val_inv, one_mul]
  -- `B` is also a localization of that first-stage localization
  let _ : Algebra (Localization.Away (d : A)) B := (μ₀ : Localization.Away (d : A) →+* B).toAlgebra
  have htow : IsScalarTower A (Localization.Away (d : A)) B :=
    .of_algebraMap_eq fun x => (hμ₀alg x).symm
  have hple : Submonoid.powers (d : A) ≤ 𝔭.primeCompl := by
    rintro _ ⟨k, rfl⟩
    exact pow_mem d.2 k
  have _ : IsLocalization (𝔭.primeCompl.map (algebraMap A (Localization.Away (d : A)))) B :=
    IsLocalization.isLocalization_of_submonoid_le (Localization.Away (d : A)) B
      (Submonoid.powers (d : A)) 𝔭.primeCompl hple
  -- each relation is annihilated by an element outside `𝔭`
  have hkill : ∀ r : {x // x ∈ sset}, ∃ t : A, t ∈ 𝔭.primeCompl ∧
      algebraMap A (Localization.Away (d : A)) t * θ₀ (r : MvPolynomial (Fin n) A) = 0 := by
    intro r
    have hmem : (r : MvPolynomial (Fin n) A) ∈ RingHom.ker ψ.toRingHom :=
      hsset ▸ Ideal.subset_span r.2
    have hr0 : algebraMap (Localization.Away (d : A)) B (θ₀ (r : MvPolynomial (Fin n) A))
        = algebraMap (Localization.Away (d : A)) B 0 := by
      rw [map_zero]
      change μ₀ (θ₀ (r : MvPolynomial (Fin n) A)) = 0
      rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply,
        show ψ (r : MvPolynomial (Fin n) A) = 0 from RingHom.mem_ker.mp hmem, map_zero]
    obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq
      (M := 𝔭.primeCompl.map (algebraMap A (Localization.Away (d : A)))) hr0
    obtain ⟨t, ht, hct⟩ := c.2
    exact ⟨t, ht, by rw [hct]; simpa using hc⟩
  choose t ht hts using hkill
  set u : A := ∏ r : {x // x ∈ sset}, t r
  have hu' : u ∈ 𝔭.primeCompl := Submonoid.prod_mem _ fun r _ => ht r
  have hgmem : (d : A) * u ∈ 𝔭.primeCompl := mul_mem d.2 hu'
  -- the second-stage localization, away from `d * u`
  have hgunit : IsUnit (algebraMap A (Localization.Away ((d : A) * u)) ((d : A) * u)) :=
    IsLocalization.map_units _
      (⟨(d : A) * u, Submonoid.mem_powers _⟩ : Submonoid.powers ((d : A) * u))
  have hdunit2 : IsUnit (algebraMap A (Localization.Away ((d : A) * u)) (d : A)) :=
    isUnit_of_mul_isUnit_left (by rwa [← map_mul])
  have htunit : ∀ r : {x // x ∈ sset},
      IsUnit (algebraMap A (Localization.Away ((d : A) * u)) (t r)) := by
    intro r
    obtain ⟨c, hc⟩ := (Finset.dvd_prod_of_mem t (Finset.mem_univ r)).mul_left (d : A)
    refine isUnit_of_mul_isUnit_left (y := algebraMap A _ c) ?_
    rwa [← map_mul, ← hc]
  set ν : Localization.Away (d : A) →ₐ[A] Localization.Away ((d : A) * u) :=
    IsLocalization.Away.liftAlgHom (f := Algebra.ofId A (Localization.Away ((d : A) * u)))
      (d : A) hdunit2
  have hνalg : ∀ x : A, ν (algebraMap A (Localization.Away (d : A)) x)
      = algebraMap A (Localization.Away ((d : A) * u)) x :=
    fun x => IsLocalization.Away.lift_eq (d : A) hdunit2 x
  set χ : MvPolynomial (Fin n) A →ₐ[A] Localization.Away ((d : A) * u) := ν.comp θ₀ with hχ
  have hsub : Ideal.span (sset : Set (MvPolynomial (Fin n) A))
      ≤ RingHom.ker (χ : MvPolynomial (Fin n) A →+* Localization.Away ((d : A) * u)) := by
    refine Ideal.span_le.mpr fun y hy => ?_
    have h0 := congrArg ν (hts ⟨y, hy⟩)
    rw [map_mul, map_zero, hνalg] at h0
    refine RingHom.mem_ker.mpr ((htunit ⟨y, hy⟩).mul_left_cancel ?_)
    rw [mul_zero]
    change algebraMap A (Localization.Away ((d : A) * u)) (t ⟨y, hy⟩) * χ y = 0
    rwa [hχ, AlgHom.comp_apply]
  have hkerχ : ∀ x ∈ RingHom.ker ψ.toRingHom, χ x = 0 := fun x hx =>
    RingHom.mem_ker.mp (hsub (by rwa [hsset]))
  set θ : P →ₐ[A] Localization.Away ((d : A) * u) :=
    (Ideal.Quotient.liftₐ (RingHom.ker ψ.toRingHom) χ hkerχ).comp
      (Ideal.quotientKerAlgEquivOfSurjective hψ).symm.toAlgHom with hθ
  have hθψ : ∀ x, θ (ψ x) = χ x := by
    intro x
    have hsy : (Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ x)
        = Ideal.Quotient.mk (RingHom.ker ψ.toRingHom) x :=
      (AlgEquiv.symm_apply_eq _).mpr rfl
    rw [hθ, AlgHom.comp_apply]
    change (Ideal.Quotient.liftₐ (RingHom.ker ψ.toRingHom) χ hkerχ)
      ((Ideal.quotientKerAlgEquivOfSurjective hψ).symm (ψ x)) = χ x
    rw [hsy]
    rfl
  obtain ⟨μ, hμalg⟩ := hlift _ hgmem
  have hμν : (μ.comp ν : Localization.Away (d : A) →+* B) = (μ₀ : _ →+* B) :=
    IsLocalization.ringHom_ext (Submonoid.powers (d : A))
      (RingHom.ext fun x => by
        change μ (ν (algebraMap A (Localization.Away (d : A)) x)) = μ₀ (algebraMap _ _ x)
        rw [hνalg, hμalg, hμ₀alg])
  refine ⟨(d : A) * u, hgmem, θ, μ, AlgHom.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hψ y
  rw [AlgHom.comp_apply, hθψ, hχ, AlgHom.comp_apply,
    show μ (ν (θ₀ x)) = μ₀ (θ₀ x) from RingHom.congr_fun hμν (θ₀ x),
    ← AlgHom.comp_apply, hcomp, AlgHom.comp_apply]

open CategoryTheory in
/-- **A localization at a prime is ind-étale**: it is a filtered colimit of the localizations away
from the elements outside the prime, each of which is étale. -/
theorem CommAlgCat.ind_etale_atPrime (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (𝔭 : Ideal A) [𝔭.IsPrime] [IsLocalization.AtPrime B 𝔭] :
    (CommAlgCat.etale.{u} A).ind.{u} (CommAlgCat.of A B) := by
  rw [CommAlgCat.ind_etale_iff_ind_algebraMap, MorphismProperty.ind_iff_ind_underMk,
    CommRingCat.ind_under_iff_exists_factorization _
      (fun (C : Under (CommRingCat.of A)) (h : CommRingCat.etale.underObj C) =>
        (RingHom.Etale.iff_flat_and_formallyUnramified.mp h).2.2)]
  intro Pu hP f
  let _ : Algebra A Pu.right := (CommRingCat.Hom.hom Pu.hom).toAlgebra
  have hfp : Algebra.FinitePresentation A Pu.right := RingHom.finitePresentation_algebraMap.mp hP
  let φ : Pu.right →ₐ[A] B :=
    { CommRingCat.Hom.hom f.right with
      commutes' := fun r => congrArg (fun h => CommRingCat.Hom.hom h r) (Under.w f) }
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

end
