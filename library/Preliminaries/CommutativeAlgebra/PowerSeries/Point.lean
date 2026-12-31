/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Preliminaries.CommutativeAlgebra.IntegralClosure.NormalExtension
import Preliminaries.CommutativeAlgebra.PowerSeries.AlgebraicIndependent
import Preliminaries.CommutativeAlgebra.PowerSeries.FiniteExtension

/-!
# The points of an affine variety with values in the power series ring

Every closed point of an affine variety over an algebraically closed field `k` is the closed point
of a morphism from $\mathrm{Spec}\,k[[t]]$ that maps the generic point to the generic point.  By
Noether normalization the variety is finite over an affine space, where algebraically independent
power series give such a morphism.  It is lifted over a finite extension of $k((t))$, in which the
integral closure of $k[[t]]$ is a power series ring again.

## Main results

* `AlgHom.exists_injective_powerSeries`: the morphism, in terms of rings.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 1, Theorem 2, footnote.

## Tags

power series, Noether normalization, affine variety
-/

@[expose] public section

open PowerSeries
open scoped LaurentSeries

universe u v

variable {k : Type u} [Field k]

/-- A closed point `φ` of an affine scheme of finite type: there are a finite injective homomorphism
`g` from a polynomial ring and an injective homomorphism `τ` from the polynomial ring to the power
series ring whose closed point is the image of `φ`. -/
private theorem exists_noether_powerSeries {A : Type v} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (φ : A →ₐ[k] k) : ∃ (n : ℕ) (g : MvPolynomial (Fin n) k →ₐ[k] A)
      (τ : MvPolynomial (Fin n) k →ₐ[k] k⟦X⟧), Function.Injective g ∧ g.Finite ∧
      Function.Injective τ ∧ ∀ p, constantCoeff (τ p) = φ (g p) := by
  have : Nontrivial A := φ.toRingHom.domain_nontrivial
  obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  obtain ⟨f, hf, hf0⟩ := PowerSeries.exists_algebraicIndependent k n
  let s (c : Fin n → k) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
    MvPolynomial.aeval fun i ↦ .X i + .C (c i)
  let c (i : Fin n) : k := φ (g (.X i))
  have hs : (s (-c)).comp (s c) = AlgHom.id k _ := by
    ext i : 1
    simp [s, add_assoc]
  refine ⟨n, g, (MvPolynomial.aeval f).comp (s c), hg, hfin, ?_, fun p ↦ ?_⟩
  · rw [AlgHom.coe_comp]
    exact Function.Injective.comp hf
      (Function.LeftInverse.injective (g := s (-c)) (DFunLike.congr_fun hs))
  · let ε : k⟦X⟧ →ₐ[k] k := { constantCoeff with commutes' r := by simp }
    have hε (f) : ε f = constantCoeff f := rfl
    refine congr($(show (ε.comp (MvPolynomial.aeval f)).comp (s c) = φ.comp g from ?_) p)
    ext i
    simp [s, c, hε, hf0]

/-- Let `P` be a subring of the power series ring and `N` a finite extension of its fraction field.
Then `N` is contained in a finite extension of the field of Laurent series. -/
private theorem exists_ringHom_of_finiteDimensional {P : Type*} [CommRing P] (τ : P →+* k⟦X⟧)
    (hτ : Function.Injective τ) (K N : Type*) [Field K] [Algebra P K] [IsFractionRing P K] [Field N]
    [Algebra K N] [Algebra P N] [IsScalarTower P K N] [FiniteDimensional K N] :
    ∃ L : IntermediateField k⸨X⸩ (AlgebraicClosure k⸨X⸩), FiniteDimensional k⸨X⸩ L ∧
      ∃ j : N →+* L, ∀ p, j (algebraMap P N p) = algebraMap k⟦X⟧ L (τ p) := by
  let Ω := AlgebraicClosure k⸨X⸩
  let i : K →+* Ω := (algebraMap k⸨X⸩ Ω).comp
    (IsFractionRing.map (A := P) (B := k⟦X⟧) (K := K) (L := k⸨X⸩) (j := τ) hτ)
  let : Algebra K Ω := i.toAlgebra
  let j : N →ₐ[K] Ω := IsAlgClosed.lift
  let b := Module.finBasis K N
  let L : IntermediateField k⸨X⸩ Ω := IntermediateField.adjoin k⸨X⸩ (Set.range (j ∘ b))
  have hj (x : N) : j x ∈ L := by
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun l _ ↦ ?_
    rw [map_smul, Algebra.smul_def]
    exact mul_mem (L.algebraMap_mem _) (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
  refine ⟨L, IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x,
    j.toRingHom.codRestrict L.toSubfield hj, fun p ↦ Subtype.ext ?_⟩
  change j (algebraMap P N p) = algebraMap k⸨X⸩ Ω (algebraMap k⟦X⟧ k⸨X⸩ (τ p))
  rw [IsScalarTower.algebraMap_apply P K N, AlgHom.commutes]
  exact congrArg (algebraMap k⸨X⸩ Ω) (IsLocalization.map_eq ..)

/-- Let `N` be a finite normal extension of the fraction field of the integrally closed domain `P`
and `A` an integral extension of `P` in `N`.  Let `m` be a prime ideal of `A` and `q` one of the
integral closure of `P` in `N` over the same prime ideal of `P`.  There is an injective homomorphism
over `P` from `A` to the integral closure under which the preimage of `q` is `m`: the automorphisms
of `N` act transitively on the prime ideals over one of `P`. -/
private theorem exists_ringHom_comap_eq {P A : Type*} [CommRing P] [IsIntegrallyClosed P]
    [CommRing A] [Algebra P A] (K N : Type*) [Field K] [Algebra P K]
    [IsFractionRing P K] [Field N] [Algebra K N] [Algebra P N] [IsScalarTower P K N] [Normal K N]
    [FiniteDimensional K N] [Algebra A N] [IsScalarTower P A N]
    (hA : Function.Injective (algebraMap A N)) [Algebra.IsIntegral P A] (m : Ideal A) [m.IsPrime]
    (q : Ideal (integralClosure P N)) [q.IsPrime] (h : q.under P = m.under P) :
    ∃ κ : A →+* integralClosure P N, Function.Injective κ ∧
      (∀ p, κ (algebraMap P A p) = algebraMap P _ p) ∧ q.comap κ = m := by
  let B := integralClosure P N
  let ι : A →+* B := (algebraMap A N).codRestrict B fun a ↦
    (Algebra.IsIntegral.isIntegral a).algebraMap
  let : Algebra A B := ι.toAlgebra
  have : IsScalarTower P A B := .of_algebraMap_eq fun p ↦
    Subtype.ext (IsScalarTower.algebraMap_apply P A N p)
  have : Algebra.IsIntegral A B := .tower_top P
  have hι : Function.Injective ι := fun a b h ↦ hA congr(($h).1)
  obtain ⟨Q, hQ, hQm⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain m
    (by rw [(RingHom.injective_iff_ker_eq_bot (algebraMap A B)).1 hι]; exact bot_le)
  have h1 : Q.under P = q.under P := by
    rw [h, ← hQm]
    ext p
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, ← IsScalarTower.algebraMap_apply]
  obtain ⟨σ, hσ⟩ := exists_galRestrict_comap_eq P K N B Q q h1
  let s := galRestrict P K N B σ
  refine ⟨(s : B →+* B).comp ι, s.injective.comp hι, fun p ↦ ?_, ?_⟩
  · exact (congrArg s (IsScalarTower.algebraMap_apply P A B p).symm).trans (s.commutes p)
  · rw [← Ideal.comap_comap]
    exact (congrArg (Ideal.comap ι) hσ).trans hQm

/-- The lift of the morphism `τ` along the finite ring extension `A` of `P`, to the integral closure
of the power series ring in a finite extension of the field of Laurent series.  Its closed point is
the given prime ideal `m` of `A` over that of `τ`. -/
private theorem exists_lift_integralClosure [IsAlgClosed k] {P A : Type*} [CommRing P]
    [IsIntegrallyClosed P] [CommRing A] [Algebra P A] (τ : P →+* k⟦X⟧) (hτ : Function.Injective τ)
    (K N : Type*) [Field K] [Algebra P K] [IsFractionRing P K] [Field N] [Algebra K N] [Algebra P N]
    [IsScalarTower P K N] [Normal K N] [FiniteDimensional K N] [Algebra A N] [IsScalarTower P A N]
    (hA : Function.Injective (algebraMap A N)) [Algebra.IsIntegral P A] (m : Ideal A) [m.IsPrime]
    (hm : ∀ p, constantCoeff (τ p) = 0 ↔ algebraMap P A p ∈ m) :
    ∃ L : IntermediateField k⸨X⸩ (AlgebraicClosure k⸨X⸩), FiniteDimensional k⸨X⸩ L ∧
      ∃ θ : A →+* integralClosure k⟦X⟧ L, Function.Injective θ ∧
        (∀ p, θ (algebraMap P A p) = algebraMap k⟦X⟧ _ (τ p)) ∧ ∀ a, IsUnit (θ a) ↔ a ∉ m := by
  obtain ⟨L, hL, j, hj⟩ := exists_ringHom_of_finiteDimensional τ hτ K N
  let D := integralClosure k⟦X⟧ L
  have := finite_integralClosure (k := k) L
  have : IsIntegrallyClosed D := integralClosure.isIntegrallyClosedOfFiniteExtension k⸨X⸩
  have : FaithfulSMul k⟦X⟧ L := .trans k⟦X⟧ k⸨X⸩ L
  let : Algebra k D := ((algebraMap k⟦X⟧ D).comp (algebraMap k k⟦X⟧)).toAlgebra
  have : IsScalarTower k k⟦X⟧ D := .of_algebraMap_eq' rfl
  have : IsLocalRing D := (nonempty_algEquiv_of_finite (k := k) D).some.symm.toRingEquiv.isLocalRing
  let ψ : integralClosure P N →+* D := (j.comp (integralClosure P N).val.toRingHom).codRestrict D
    fun x ↦ x.2.map_of_comp_eq τ j (RingHom.ext fun p ↦ (hj p).symm)
  have hψ : Function.Injective ψ := fun a b h ↦ Subtype.ext (j.injective congr(($h).1))
  have hψP (p : P) : ψ (algebraMap P _ p) = algebraMap k⟦X⟧ D (τ p) := Subtype.ext (hj p)
  obtain ⟨κ, hκ, hκP, hκm⟩ := exists_ringHom_comap_eq K N hA m
      ((IsLocalRing.maximalIdeal D).comap ψ) <| by
    ext p
    rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap, hψP, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, isUnit_map_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not, hm]
  refine ⟨L, hL, ψ.comp κ, hψ.comp hκ, fun p ↦ (congrArg ψ (hκP p)).trans (hψP p), fun a ↦ ?_⟩
  rw [← hκm, Ideal.mem_comap, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not, RingHom.comp_apply]

/-- A homomorphism from `A` to the integral closure of the power series ring in a finite extension
of the field of Laurent series, with closed point `φ`, gives one to the power series ring: the
integral closure is a power series ring. -/
private theorem exists_algHom_of_integralClosure [IsAlgClosed k] {A : Type*} [CommRing A]
    [Algebra k A] (φ : A →ₐ[k] k) (L : IntermediateField k⸨X⸩ (AlgebraicClosure k⸨X⸩))
    [FiniteDimensional k⸨X⸩ L] (θ : A →+* integralClosure k⟦X⟧ L) (hθ : Function.Injective θ)
    (hθk : ∀ c, θ (algebraMap k A c) = algebraMap k⟦X⟧ _ (algebraMap k k⟦X⟧ c))
    (hθm : ∀ a, IsUnit (θ a) ↔ a ∉ RingHom.ker φ) :
    ∃ τ : A →ₐ[k] k⟦X⟧, Function.Injective τ ∧ ∀ a, constantCoeff (τ a) = φ a := by
  let D := integralClosure k⟦X⟧ L
  have := finite_integralClosure (k := k) L
  have : IsIntegrallyClosed D := integralClosure.isIntegrallyClosedOfFiniteExtension k⸨X⸩
  have : FaithfulSMul k⟦X⟧ L := .trans k⟦X⟧ k⸨X⸩ L
  let : Algebra k D := ((algebraMap k⟦X⟧ D).comp (algebraMap k k⟦X⟧)).toAlgebra
  have : IsScalarTower k k⟦X⟧ D := .of_algebraMap_eq' rfl
  obtain ⟨e⟩ := nonempty_algEquiv_of_finite (k := k) D
  let τ : A →ₐ[k] k⟦X⟧ := e.toAlgHom.comp { θ with commutes' := hθk }
  refine ⟨τ, e.injective.comp hθ, fun a ↦ ?_⟩
  have h1 : ¬ IsUnit (τ (a - algebraMap k A (φ a))) := by
    refine fun h ↦ (hθm _).1 ((MulEquiv.isUnit_map e).1 h) ?_
    simp
  rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not, map_sub, map_sub, sub_eq_zero] at h1
  simpa using h1

/-- The extension of the fraction fields of a finite extension of domains is finite. -/
private theorem finiteDimensional_fractionRing {P A K E : Type*} [CommRing P] [CommRing A]
    [Algebra P A] [Module.Finite P A] [Field K] [Algebra P K] [Field E] [Algebra A E]
    [IsFractionRing A E] [Algebra K E] [Algebra P E] [IsScalarTower P A E] [IsScalarTower P K E] :
    FiniteDimensional K E := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := P) (M := A)
  let F : IntermediateField K E := IntermediateField.adjoin K (algebraMap A E '' s)
  have hF : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin <| by
    rintro _ ⟨a, -, rfl⟩
    exact ((Algebra.IsIntegral.isIntegral (R := P) a).map
      (IsScalarTower.toAlgHom P A E)).tower_top
  have hA (a : A) : algebraMap A E a ∈ F := by
    induction hs.ge (Submodule.mem_top (x := a)) using Submodule.span_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul p x _ hx =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply P K E]
      exact mul_mem (F.algebraMap_mem _) hx
  have h : F = ⊤ := eq_top_iff.2 fun x _ ↦ by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A x
    exact div_mem (hA a) (hA b)
  exact Module.Finite.of_surjective F.val.toLinearMap fun x ↦
    ⟨⟨x, h ▸ IntermediateField.mem_top⟩, rfl⟩

/-- Let `A` be a finitely generated domain over an algebraically closed field `k` and `φ` a closed
point of its spectrum.  There is an injective homomorphism from `A` to $k[[t]]$ whose constant
coefficient is `φ`: a morphism from $\mathrm{Spec}\,k[[t]]$ that maps the closed point to `φ` and
the generic point to the generic point ([KKMS73, Ch. I, §1, Theorem 2, footnote]). -/
theorem AlgHom.exists_injective_powerSeries [IsAlgClosed k] {A : Type v} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (φ : A →ₐ[k] k) :
    ∃ τ : A →ₐ[k] k⟦X⟧, Function.Injective τ ∧ ∀ a, constantCoeff (τ a) = φ a := by
  obtain ⟨n, g, τ₀, hg, hfin, hτ₀, hφ⟩ := exists_noether_powerSeries φ
  let P := MvPolynomial (Fin n) k
  let : Algebra P A := g.toRingHom.toAlgebra
  have : Module.Finite P A := hfin
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).2 hg
  let E := FractionRing A
  let K := FractionRing P
  let : Algebra K E := FractionRing.liftAlgebra P E
  have : IsScalarTower P K E := FractionRing.isScalarTower_liftAlgebra P E
  have : FiniteDimensional K E := finiteDimensional_fractionRing (P := P) (A := A)
  let N := IntermediateField.normalClosure K E (AlgebraicClosure E)
  let : Algebra A N := ((algebraMap E N).comp (algebraMap A E)).toAlgebra
  let : Algebra P N := ((algebraMap K N).comp (algebraMap P K)).toAlgebra
  have : IsScalarTower P K N := .of_algebraMap_eq' rfl
  have : IsScalarTower P A N := .of_algebraMap_eq fun p ↦ by
    change algebraMap K N (algebraMap P K p) = algebraMap E N (algebraMap A E (algebraMap P A p))
    rw [← IsScalarTower.algebraMap_apply P A E, IsScalarTower.algebraMap_apply P K E,
      ← IsScalarTower.algebraMap_apply K E N]
  have hAN : Function.Injective (algebraMap A N) :=
    (algebraMap E N).injective.comp (IsFractionRing.injective A E)
  have hm : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
  obtain ⟨L, hL, θ, hθ, hθP, hθm⟩ := exists_lift_integralClosure τ₀.toRingHom hτ₀ K N hAN
    (RingHom.ker φ) fun p ↦ (Eq.congr_left (hφ p)).trans RingHom.mem_ker.symm
  refine exists_algHom_of_integralClosure φ L θ hθ (fun c ↦ ?_) hθm
  rw [← g.commutes c]
  exact (hθP _).trans (congrArg _ (τ₀.commutes c))
