/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/TotalFractionRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Flat.TowerLTensor
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Polynomial.Subring
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced

/-!
# The integral closure in the total ring of fractions

The total ring of fractions of a reduced ring `A` with finitely many minimal primes `p` is the
product of the fraction fields of the rings `A ⧸ p`, and the integral closure of `A` in it is the
product of the integral closures of the rings `A ⧸ p` in their fraction fields.

## Main results

* `AlgebraicGeometry.finite_minimalPrimes_of_affine_open`: the ring of an affine open of a scheme
  whose quasi-compact opens have finitely many irreducible components has finitely many minimal
  primes.
* `minimalPrimes.totalFractionRing_algEquiv_pi_fractionRing_quotient`: the total ring of fractions.
* `minimalPrimes.integralClosure_fractionRing_algEquiv_pi_quotient`: the integral closure.

## References

* [Stacks Project, Tag 035P](https://stacks.math.columbia.edu/tag/035P)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **Stacks 035P.** If every quasi-compact open of a scheme has finitely many irreducible
components, the ring of an affine open has finitely many minimal primes. -/
@[stacks 035P "minimal_primes"]
theorem finite_minimalPrimes_of_affine_open
    {X : Scheme.{u}}
    {A : Type u} [CommRing A]
    (hX : ∀ (V : X.Opens), IsCompact (V : Set X) → (irreducibleComponents V).Finite)
    (U : X.Opens) (e : Spec (.of A) ≅ (U : Scheme)) :
    (minimalPrimes A).Finite := by
  let f := e.hom.homeomorph
  have hU : IsAffineOpen U := .of_isIso e.inv
  have : Finite ↑(irreducibleComponents U) := (hX U hU.isCompact).to_subtype
  let ce := irreducibleComponentsEquivOfIsPreirreducibleFiber
    (f := f) f.continuous f.isOpenMap
      (fun x => (Set.subsingleton_singleton.preimage f.injective).isPreirreducible) f.surjective
  exact Set.finite_coe_iff.mp <|
    Finite.of_equiv _ (ce.toEquiv.trans (minimalPrimes.equivIrreducibleComponents A).symm.toEquiv)

end AlgebraicGeometry

namespace minimalPrimes

/-- The homomorphism of `A`-algebras from the quotient of a reduced ring by a minimal prime to the
localization at this prime. -/
private noncomputable def quotientToAtPrime
    {A : Type*} [CommRing A] {p : Ideal A} [p.IsPrime]
    (hp : p ∈ minimalPrimes A) [IsReduced A] :
    (A ⧸ p) →ₐ[A] Localization.AtPrime p :=
  Ideal.Quotient.liftₐ p
    { toRingHom := algebraMap A (Localization.AtPrime p)
      commutes' := fun _ => rfl }
    (fun x hx => algebraMap_eq_zero_of_mem_minimalPrime A p hp x hx)

/-- The homomorphism `quotientToAtPrime` is injective. -/
private lemma quotientToAtPrime_injective
    {A : Type*} [CommRing A] {p : Ideal A} [p.IsPrime]
    (hp : p ∈ minimalPrimes A) [IsReduced A] :
    Function.Injective (quotientToAtPrime hp) := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hzero : algebraMap A (Localization.AtPrime p) (x - y) = 0 :=
    (map_sub _ x y).trans (sub_eq_zero.mpr hxy)
  obtain ⟨s, hs⟩ := (algebraMap_eq_zero_iff_atPrime (R := A) p (x - y)).mp hzero
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).2
    (mem_prime_of_smul_eq_zero A p (x - y) s s.property hs)

/-- The localization of a reduced ring at a minimal prime is the fraction field of the
quotient by that prime. -/
private theorem quotientToAtPrimeFractionRing
    {A : Type*} [CommRing A] {p : Ideal A} [p.IsPrime]
    (hp : p ∈ minimalPrimes A) [IsReduced A] :
    letI : Algebra (A ⧸ p) (Localization.AtPrime p) := (quotientToAtPrime hp).toAlgebra
    IsFractionRing (A ⧸ p) (Localization.AtPrime p) := by
  let : Algebra (A ⧸ p) (Localization.AtPrime p) := (quotientToAtPrime hp).toAlgebra
  let : Field (Localization.AtPrime p) :=
    (isField_localizationAtPrime_of_minimal A p hp).toField
  have : FaithfulSMul (A ⧸ p) (Localization.AtPrime p) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (quotientToAtPrime_injective hp)
  refine @IsFractionRing.of_field (A ⧸ p) _ (Localization.AtPrime p) _ _ _ fun z => ?_
  obtain ⟨x, hx⟩ := IsLocalization.surj p.primeCompl z
  have hsm : algebraMap (A ⧸ p) (Localization.AtPrime p)
      (Ideal.Quotient.mk p (x.2 : A)) ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr
      fun h => x.2.2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  exact ⟨Ideal.Quotient.mk p x.1, Ideal.Quotient.mk p (x.2 : A), (eq_div_iff hsm).2 hx⟩

/-- The `A`-algebra structure on an `A ⧸ I`-algebra, through the quotient map. -/
private abbrev algebraOfQuotient {A : Type*} [CommRing A] (I : Ideal A) (S : Type*) [CommRing S]
    [Algebra (A ⧸ I) S] : Algebra A S :=
  ((algebraMap (A ⧸ I) S).comp (Ideal.Quotient.mk I)).toAlgebra

/-- **Stacks 035P.** The total ring of fractions of a reduced ring with finitely many minimal primes
is the product of the fraction fields of its quotients by the minimal primes. -/
@[stacks 035P "total_fraction_ring", ega "II 6.5.1" "partial"]
theorem totalFractionRing_algEquiv_pi_fractionRing_quotient
    {A : Type*} [CommRing A] [IsReduced A] (hA : (minimalPrimes A).Finite) :
    letI : (p : minimalPrimes A) → Algebra A (FractionRing (A ⧸ (p : Ideal A))) :=
      fun p => ((algebraMap (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A)))).comp
        (Ideal.Quotient.mk (p : Ideal A))).toAlgebra
    Nonempty (FractionRing A ≃ₐ[A]
      (∀ p : minimalPrimes A, FractionRing (A ⧸ (p : Ideal A)))) := by
  have : Finite (minimalPrimes A) := hA
  have : ∀ p : minimalPrimes A, (p : Ideal A).IsPrime :=
    fun p => p.property.left.left
  let : (p : minimalPrimes A) → Algebra A (FractionRing (A ⧸ (p : Ideal A))) :=
    fun p => algebraOfQuotient (p : Ideal A) _
  have : IsLocalization (nonZeroDivisors A)
      (∀ p : minimalPrimes A, Localization.AtPrime (p : Ideal A)) :=
    isLocalization_pi_localization_atPrime (fun p : minimalPrimes A => (p : Ideal A))
      (fun p => p.property) Subtype.val_injective (fun p hp => ⟨⟨p, hp⟩, rfl⟩)
  let e := IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A)
    (∀ p : minimalPrimes A, Localization.AtPrime (p : Ideal A))
  let eloc : (∀ p : minimalPrimes A, FractionRing (A ⧸ (p : Ideal A))) ≃ₐ[A]
      (∀ p : minimalPrimes A, Localization.AtPrime (p : Ideal A)) :=
    AlgEquiv.piCongrRight (fun p : minimalPrimes A => by
      let : Algebra (A ⧸ (p : Ideal A)) (Localization.AtPrime (p : Ideal A)) :=
        (quotientToAtPrime p.property).toAlgebra
      have : IsFractionRing (A ⧸ (p : Ideal A)) (Localization.AtPrime (p : Ideal A)) :=
        quotientToAtPrimeFractionRing p.property
      let f := IsLocalization.algEquiv (nonZeroDivisors (A ⧸ (p : Ideal A)))
        (FractionRing (A ⧸ (p : Ideal A))) (Localization.AtPrime (p : Ideal A))
      exact AlgEquiv.ofRingEquiv (f := f.toRingEquiv) fun x => f.commutes (Ideal.Quotient.mk _ x))
  exact ⟨e.trans eloc.symm⟩

/-- The integral closure in a finite product is the product of the integral closures. -/
private noncomputable def integralClosurePiEquiv
    (R : Type*) [CommRing R] {ι : Type*} [Finite ι] (S : ι → Type*)
    [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)] :
    integralClosure R (∀ i, S i) ≃ₐ[R] ∀ i, integralClosure R (S i) :=
  { toFun := fun x i ↦ ⟨x.1 i, (isIntegral_pi_iff_const x.1).mp x.2 i⟩
    invFun := fun x ↦ ⟨fun i ↦ (x i).1, (isIntegral_pi_iff_const _).mpr fun i ↦ (x i).2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
    commutes' := fun _ ↦ rfl }

/-- Integrality over a ring and over a quotient of it agree, when the algebra structures are
compatible. -/
private theorem isIntegral_quotient_iff
    {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) [Algebra R S] [Algebra (R ⧸ I) S]
    (h : ∀ r : R, algebraMap R S r = algebraMap (R ⧸ I) S (Ideal.Quotient.mk I r))
    (x : S) : IsIntegral R x ↔ IsIntegral (R ⧸ I) x := by
  have : IsScalarTower R (R ⧸ I) S := IsScalarTower.of_algebraMap_eq h
  have : Algebra.IsIntegral R (R ⧸ I) :=
    Algebra.IsIntegral.of_surjective (Ideal.Quotient.mkₐ R I) Ideal.Quotient.mk_surjective
  exact ⟨IsIntegral.tower_top, isIntegral_trans x⟩

/-- The integral closure over a ring and over a quotient of it agree, when the algebra
structures are compatible. -/
private noncomputable def integralClosureQuotientEquiv
    (R S : Type*) [CommRing R] [CommRing S] (I : Ideal R) [Algebra R S]
    [Algebra (R ⧸ I) S] [Algebra R (integralClosure (R ⧸ I) S)]
    (h : ∀ r : R, algebraMap R S r = algebraMap (R ⧸ I) S (Ideal.Quotient.mk I r)) :
    (∀ r : R, ((algebraMap R (integralClosure (R ⧸ I) S) r :
      integralClosure (R ⧸ I) S) : S) = algebraMap R S r) →
    integralClosure R S ≃ₐ[R] integralClosure (R ⧸ I) S :=
  fun h' ↦
  { toFun := fun x ↦ ⟨x.1, (isIntegral_quotient_iff I h x.1).mp x.2⟩
    invFun := fun x ↦ ⟨x.1, (isIntegral_quotient_iff I h x.1).mpr x.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
    commutes' := fun r ↦ Subtype.ext (h' r).symm }

/-- **Stacks 035P.** The integral closure of a reduced ring with finitely many minimal primes in its
total ring of fractions is the product of the integral closures of its quotients by the minimal
primes in their fraction fields. -/
@[stacks 035P "integral_closure_product", ega "II 6.4.7" "integral closure product"]
theorem integralClosure_fractionRing_algEquiv_pi_quotient
    {A : Type*} [CommRing A] [IsReduced A] (hA : (minimalPrimes A).Finite) :
    letI : (p : minimalPrimes A) →
        Algebra A
          (integralClosure (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A)))) :=
      fun p =>
        ((algebraMap (A ⧸ (p : Ideal A))
          (integralClosure (A ⧸ (p : Ideal A))
            (FractionRing (A ⧸ (p : Ideal A))))).comp
          (Ideal.Quotient.mk (p : Ideal A))).toAlgebra
    Nonempty
      (integralClosure A (FractionRing A) ≃ₐ[A]
        (∀ p : minimalPrimes A,
          integralClosure (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A))))) := by
  classical
  have : Finite (minimalPrimes A) := hA
  let (p : minimalPrimes A) : Algebra A (FractionRing (A ⧸ (p : Ideal A))) :=
    algebraOfQuotient (p : Ideal A) _
  let (p : minimalPrimes A) : Algebra A
      (integralClosure (A ⧸ (p : Ideal A)) (FractionRing (A ⧸ (p : Ideal A)))) :=
    algebraOfQuotient (p : Ideal A) _
  obtain ⟨e⟩ := totalFractionRing_algEquiv_pi_fractionRing_quotient hA
  let e' :=
    ((integralClosure A (FractionRing A)).equivMapOfInjective e.toAlgHom e.injective).trans
      (Subalgebra.equivOfEq _ _ (integralClosure_map_algEquiv e))
  exact ⟨e'.trans ((integralClosurePiEquiv A _).trans
    (AlgEquiv.piCongrRight fun p : minimalPrimes A ↦
      integralClosureQuotientEquiv A (FractionRing (A ⧸ (p : Ideal A))) (p : Ideal A)
        (fun _ ↦ rfl) (fun _ ↦ rfl)))⟩

end minimalPrimes
