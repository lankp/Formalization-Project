/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.Tags.EgaSgaAttribute
import Mathlib.RingTheory.PicardGroup

/-!
# Descent of N-1 and N-2 along finite extensions

## Main results

* `isN1_of_finite_of_isN1`, `isJapaneseRing_of_finite_of_isJapaneseRing`: let `R ⊆ S` be a finite
  extension of domains with `R` Noetherian. If `S` is N-1, or N-2, then so is `R`.
* `isN1_iff_isJapaneseRing_of_charZero`: in characteristic zero, N-1 and N-2 are equivalent for a
  Noetherian domain.

## References

* [Stacks Project, Tag 032K](https://stacks.math.columbia.edu/tag/032K)
* [Stacks Project, Tag 032M](https://stacks.math.columbia.edu/tag/032M)
-/

@[expose] public section

universe u v

/-- Let `S` be finite over a Noetherian ring `R`.  If the integral closure of `S` in an `S`-algebra
`L` is finite over `S`, and `K` embeds into `L` over `R`, then the integral closure of `R` in `K` is
finite. -/
theorem module_finite_integralClosure_of_finite_of_injective {R K L : Type*} (S : Type*)
  [CommRing R]
    [IsNoetherianRing R] [CommRing S] [Algebra R S] [Module.Finite R S] [CommRing K] [Algebra R K]
    [CommRing L] [Algebra R L] [Algebra S L] [IsScalarTower R S L] (φ : K →ₐ[R] L)
    (hφ : Function.Injective φ) (hS : Module.Finite S (integralClosure S L)) :
    Module.Finite R (integralClosure R K) :=
  module_finite_integralClosure_of_injective φ hφ (module_finite_integralClosure_of_finite S hS)

/-- An injective algebra map `R → S` of domains extends to a map `Frac R → Frac S`. -/
private theorem nonempty_algHom_fractionRing {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
    [IsDomain S] [Algebra R S] (hinj : Function.Injective (algebraMap R S)) :
    Nonempty (FractionRing R →ₐ[R] FractionRing S) := by
  have h : Function.Injective (Algebra.ofId R (FractionRing S)) := fun a b hab ↦ hinj <|
    FaithfulSMul.algebraMap_injective S (FractionRing S) <| by
      simpa only [Algebra.ofId_apply, IsScalarTower.algebraMap_apply R S (FractionRing S)] using hab
  exact ⟨IsFractionRing.liftAlgHom h⟩

/-- Let `S` be a domain, finite over a Noetherian domain `R` that it contains.  If `S` is N-1, then
so is `R`. -/
@[stacks 032K "(1)"]
theorem isN1_of_finite_of_isN1 (R S : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S] (hinj : Function.Injective (algebraMap R S))
    (hfin : Module.Finite R S) (hS : IsN1 S) : IsN1 R := by
  obtain ⟨φ⟩ := nonempty_algHom_fractionRing hinj
  exact module_finite_integralClosure_of_finite_of_injective S φ φ.toRingHom.injective hS

open scoped TensorProduct in
/-- Let `S` be a domain, finite over a Noetherian domain `R` that it contains.  If `S` is N-2, then
so is `R`. -/
@[stacks 032K "(2)"]
theorem isJapaneseRing_of_finite_of_isJapaneseRing (R : Type u) (S : Type v) [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S)) (hfin : Module.Finite R S)
    (hS : IsJapaneseRing S) : IsJapaneseRing R := by
  refine ⟨fun L _ _ _ _ _ ↦ ?_⟩
  obtain ⟨φ⟩ := nonempty_algHom_fractionRing hinj
  let : Algebra (FractionRing R) (FractionRing S) := φ.toRingHom.toAlgebra
  have : IsScalarTower R (FractionRing R) (FractionRing S) :=
    .of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (FractionRing S ⊗[FractionRing R] L)
  let : Field ((FractionRing S ⊗[FractionRing R] L) ⧸ I) := Ideal.Quotient.field I
  have : Module.Finite (FractionRing S) ((FractionRing S ⊗[FractionRing R] L) ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ (FractionRing S) I).toLinearMap Ideal.Quotient.mk_surjective
  let ψ : L →ₐ[R] (FractionRing S ⊗[FractionRing R] L) ⧸ I :=
    ((Ideal.Quotient.mkₐ (FractionRing R) I).comp
      Algebra.TensorProduct.includeRight).restrictScalars R
  exact module_finite_integralClosure_of_finite_of_injective S ψ ψ.toRingHom.injective
    (module_finite_integralClosure_of_isJapaneseRing hS (FractionRing S) _)

/-- A Noetherian domain of characteristic zero is N-1 if and only if it is N-2. -/
@[stacks 032M, ega "0 23.1.2" "special case"]
theorem isN1_iff_isJapaneseRing_of_charZero (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CharZero R] : IsN1 R ↔ IsJapaneseRing R := by
  refine ⟨fun h ↦ ⟨fun L _ _ _ _ _ ↦ ?_⟩, fun h ↦ h.finite (FractionRing R)⟩
  have : Module.Finite R (integralClosure R (FractionRing R)) := h
  have : IsNoetherianRing (integralClosure R (FractionRing R)) := .of_finite R _
  have : IsIntegrallyClosed (integralClosure R (FractionRing R)) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing R)
  exact module_finite_integralClosure_of_finite (integralClosure R (FractionRing R))
    (IsIntegralClosure.finite _ (FractionRing R) L _)
