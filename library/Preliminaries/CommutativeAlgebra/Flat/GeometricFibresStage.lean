/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/GeometricFibresStage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.FinitePresentation.FiniteTypeSystem
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.CommutativeAlgebra.GeometricallyIntegral.Defs

/-!
# Descent of geometrically integral fibres

Let `C` be an `A`-algebra. The fibres of `Spec C → Spec A` are geometrically integral if and only if
`C ⊗_A K` is a domain for every field `K` over `A`.

## Main definitions

* `Algebra.geometricallyIntegralFibreLocus A C`: the set of primes `p` of `A` such that `C ⊗_A K` is
  a domain for every field `K` over `A` with `ker (A → K) = p`.

## Main results

* `Algebra.geometricallyIntegral_iff_forall_isDomain_tensorProduct`,
  `Algebra.geometricallyIntegral_iff_forall_mem_geometricallyIntegralFibreLocus`: the description by
  fields and by the locus.
* `Algebra.mem_geometricallyIntegralFibreLocus_of_isPushout`,
  `Algebra.mem_geometricallyIntegralFibreLocus_of_mem_rangeComap`: the locus is compatible with base
  change `A → A'`, and descends at the primes in the image of `Spec A'`.

## References

* [Stacks Project, Tag 05FT](https://stacks.math.columbia.edu/tag/05FT)
* [Stacks Project, Tag 05FH](https://stacks.math.columbia.edu/tag/05FH)
* [Stacks Project, Tag 05FG](https://stacks.math.columbia.edu/tag/05FG)
* [Stacks Project, Tag 00R1](https://stacks.math.columbia.edu/tag/00R1)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat
open scoped TensorProduct

universe u

namespace Algebra

/-- `Spec S ⟶ Spec R` is geometrically integral if and only if `S ⊗[R] K` is a domain for every
field `K` carrying an `R`-algebra structure. -/
theorem geometricallyIntegral_iff_forall_isDomain_tensorProduct (R S : Type u) [CommRing R]
    [CommRing S] [Algebra R S] :
    GeometricallyIntegral (Spec.map (ofHom (algebraMap R S))) ↔
      ∀ (K : Type u) [Field K] [Algebra R K], IsDomain (S ⊗[R] K) := by
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  refine forall_congr' fun K ↦ ?_
  refine ⟨fun h _ _ ↦ ?_, fun h _ _ ↦ ?_⟩
  · rw [← affine_isIntegral_iff (.of (S ⊗[R] K))]
    exact ObjectProperty.prop_of_iso _ (pullbackSpecIso R S K) (h ..)
  · exact ObjectProperty.prop_of_iso _ (pullbackSpecIso R S K).symm
      ((affine_isIntegral_iff (.of (S ⊗[R] K))).mpr h)

/-- The set of primes `p` of `A` such that `C ⊗[A] K` is a domain for every field `K` over `A` with
`ker (A → K) = p`. -/
def geometricallyIntegralFibreLocus (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] :
    Set (PrimeSpectrum A) :=
  {p | ∀ (K : Type u) [Field K] [Algebra A K], RingHom.ker (algebraMap A K) = p.asIdeal →
    IsDomain (C ⊗[A] K)}

/-- `Spec C ⟶ Spec A` is geometrically integral if and only if every prime of `A` lies in the
geometrically integral fibre locus of `C`. -/
theorem geometricallyIntegral_iff_forall_mem_geometricallyIntegralFibreLocus (A C : Type u)
    [CommRing A] [CommRing C] [Algebra A C] :
    GeometricallyIntegral (Spec.map (ofHom (algebraMap A C))) ↔
      ∀ p, p ∈ geometricallyIntegralFibreLocus A C := by
  rw [geometricallyIntegral_iff_forall_isDomain_tensorProduct]
  exact ⟨fun h p K _ _ _ ↦ h K,
    fun h K _ _ ↦ h ⟨RingHom.ker (algebraMap A K), RingHom.ker_isPrime _⟩ K rfl⟩

/-- Let `K` be a field over `R` such that `ker (R → K)` lies in the image of `Spec S → Spec R`. Then
`S ⊗[R] K ≠ 0`. -/
theorem nontrivial_tensorProduct_of_mem_rangeComap {R : Type u} [CommRing R] (S : Type u)
    [CommRing S] [Algebra R S] (K : Type u) [Field K] [Algebra R K]
    (h : (⟨RingHom.ker (algebraMap R K), RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈
      Set.range (PrimeSpectrum.comap (algebraMap R S))) :
    Nontrivial (S ⊗[R] K) := by
  set p := RingHom.ker (algebraMap R K) with hpdef
  have hp : p.IsPrime := RingHom.ker_isPrime _
  let g : (R ⧸ p) →+* K := Ideal.Quotient.lift p (algebraMap R K) fun _ ha ↦ ha
  have hg : Function.Injective g := by
    rw [RingHom.injective_iff_ker_eq_bot, Ideal.ker_quotient_lift, ← hpdef]
    exact Ideal.map_quotient_self _
  let _ : Algebra p.ResidueField K := (IsFractionRing.lift hg).toAlgebra
  have : IsScalarTower R p.ResidueField K := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R K r = IsFractionRing.lift hg (algebraMap R p.ResidueField r)
    rw [← Ideal.algebraMap_quotient_residueField_mk, IsFractionRing.lift_algebraMap]
    exact (Ideal.Quotient.lift_mk _ _ _).symm
  have h1 : Nontrivial (p.ResidueField ⊗[R] S) :=
    (PrimeSpectrum.nontrivial_iff_mem_rangeComap (⟨p, hp⟩ : PrimeSpectrum R)).mpr h
  have h2 : Nontrivial (K ⊗[p.ResidueField] (p.ResidueField ⊗[R] S)) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
      (R := p.ResidueField) (A := K) (B := p.ResidueField ⊗[R] S)
      (algebraMap p.ResidueField (p.ResidueField ⊗[R] S)).injective
  have h3 : Nontrivial (K ⊗[R] S) :=
    (Algebra.TensorProduct.cancelBaseChange R p.ResidueField p.ResidueField K
      S).injective.nontrivial
  exact (Algebra.TensorProduct.comm R K S).injective.nontrivial

/-- The fibres at a field-valued point of the two sides of a pushout square are both domains or
neither is. -/
private theorem isDomain_tensorProduct_iff_of_isPushout {R A S B : Type u} [CommRing R]
    [CommRing A] [CommRing S] [CommRing B] [Algebra R A] [Algebra R S] [Algebra A B]
    [Algebra S B] [Algebra R B] [IsScalarTower R A B] [IsScalarTower R S B]
    [Algebra.IsPushout R A S B] (K : Type u) [Field K] [Algebra R K] [Algebra A K]
    [IsScalarTower R A K] : IsDomain (S ⊗[R] K) ↔ IsDomain (B ⊗[A] K) := by
  have := Algebra.IsPushout.symm ‹Algebra.IsPushout R A S B›
  exact (Algebra.IsPushout.cancelBaseChangeAlg R S A B K).toMulEquiv.isDomain_iff.symm

section Descent

variable {A R S₀ S : Type u} [CommRing A] [CommRing R] [CommRing S₀] [CommRing S]
  [Algebra A R] [Algebra A S₀] [Algebra R S] [Algebra S₀ S] [Algebra A S]
  [IsScalarTower A R S] [IsScalarTower A S₀ S] [Algebra.IsPushout A R S₀ S]

/-- Let `S = R ⊗_A S₀` and let `K` be a field over `A` with `R ⊗_A K ≠ 0`. If `S ⊗_R L` is a domain
for every field `L` over `R`, then `S₀ ⊗_A K` is a domain. -/
theorem isDomain_tensorProduct_of_nontrivial
    (hS : ∀ (L : Type u) [Field L] [Algebra R L], IsDomain (S ⊗[R] L))
    (K : Type u) [Field K] [Algebra A K] (hnt : Nontrivial (R ⊗[A] K)) :
    IsDomain (S₀ ⊗[A] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (R ⊗[A] K)
  let L := (R ⊗[A] K) ⧸ m
  let _ : Field L := Ideal.Quotient.field m
  let _ : Algebra K L :=
    ((Ideal.Quotient.mk m).comp
      (Algebra.TensorProduct.includeRight : K →ₐ[A] R ⊗[A] K).toRingHom).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a ↦
    congrArg (Ideal.Quotient.mk m)
      ((Algebra.TensorProduct.includeRight : K →ₐ[A] R ⊗[A] K).commutes a).symm
  have h1 : IsDomain (S₀ ⊗[A] L) :=
    (isDomain_tensorProduct_iff_of_isPushout L).mpr (hS L)
  have h2 : IsDomain (L ⊗[A] S₀) := (Algebra.TensorProduct.comm A L S₀).injective.isDomain
  have h3 : IsDomain (L ⊗[K] (K ⊗[A] S₀)) :=
    (Algebra.TensorProduct.cancelBaseChange A K K L S₀).injective.isDomain
  have h4 : IsDomain (K ⊗[A] S₀) :=
    (Algebra.TensorProduct.includeRight_injective (R := K) (A := L) (B := K ⊗[A] S₀)
      (RingHom.injective _)).isDomain _
  exact (Algebra.TensorProduct.comm A S₀ K).injective.isDomain

/-- Let `S = R ⊗_A S₀`. If every field-valued fibre of `R → S` is a domain, then every prime of `A`
in the image of `Spec R → Spec A` lies in the geometrically integral fibre locus of `S₀`. -/
theorem mem_geometricallyIntegralFibreLocus_of_mem_rangeComap
    (hS : ∀ (L : Type u) [Field L] [Algebra R L], IsDomain (S ⊗[R] L)) (p : PrimeSpectrum A)
    (hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A R))) :
    p ∈ geometricallyIntegralFibreLocus A S₀ := by
  intro K _ _ hker
  refine isDomain_tensorProduct_of_nontrivial hS K
    (nontrivial_tensorProduct_of_mem_rangeComap (R := A) R K ?_)
  rwa [show (⟨RingHom.ker (algebraMap A K), RingHom.ker_isPrime _⟩ : PrimeSpectrum A) = p from
    PrimeSpectrum.ext hker]

end Descent

/-- For `C' = A' ⊗_A C`, a prime of `A'` whose contraction to `A` lies in the locus of `C` lies in
the locus of `C'`, because the two fibres at a field-valued point agree. -/
theorem mem_geometricallyIntegralFibreLocus_of_isPushout {A A' C C' : Type u} [CommRing A]
    [CommRing A'] [CommRing C] [CommRing C'] [Algebra A A'] [Algebra A C] [Algebra A' C']
    [Algebra C C'] [Algebra A C'] [IsScalarTower A A' C'] [IsScalarTower A C C']
    [Algebra.IsPushout A A' C C'] (q : PrimeSpectrum A')
    (hq : PrimeSpectrum.comap (algebraMap A A') q ∈ geometricallyIntegralFibreLocus A C) :
    q ∈ geometricallyIntegralFibreLocus A' C' := by
  intro K _ _ hker
  let _ : Algebra A K := ((algebraMap A' K).comp (algebraMap A A')).toAlgebra
  have : IsScalarTower A A' K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hker' : RingHom.ker (algebraMap A K) =
      (PrimeSpectrum.comap (algebraMap A A') q).asIdeal := by
    rw [PrimeSpectrum.comap_asIdeal, ← hker]
    exact (RingHom.comap_ker (algebraMap A' K) (algebraMap A A')).symm
  exact (isDomain_tensorProduct_iff_of_isPushout K).mp (hq K hker')

end Algebra
