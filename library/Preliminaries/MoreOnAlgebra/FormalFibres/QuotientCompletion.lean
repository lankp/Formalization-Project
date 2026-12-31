/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormalFibres/RingMapProperty/QuotientCompletion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.Instances
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Field.ULift
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientCompletionMap
public import Preliminaries.MoreOnAlgebra.FormalFibres.QuasiFinite
public import Preliminaries.Tags.StacksAttribute

/-!
# Formal fibres over the quotients by primes

A Noetherian ring `R` is a `P`-ring if and only if `P` holds for the generic formal fibres of the
local rings `(R / q)ₚ`, for all primes `q ⊆ p` of `R`.

## Main results

* `propertyRing_iff_quotientCompletion_fibers`: this criterion.

## Implementation notes

The local ring `(R / q)ₚ` is the localization of `R / q` at the image of the complement of `p`.

## References

* [Stacks Project, Tag 0BIS](https://stacks.math.columbia.edu/tag/0BIS)
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe u

/-- The localization of `R / q` at the image of the complement of `p`, as the quotient of `Rₚ`. -/
private noncomputable def quotientLocalizationAlgEquiv {R : Type*} [CommRing R]
    (p q : Ideal R) [p.IsPrime] :
    Localization (p.primeCompl.map (Ideal.Quotient.mk q)) ≃ₐ[R ⧸ q]
      Localization.AtPrime p ⧸ q.map (algebraMap R (Localization.AtPrime p)) :=
  have : IsLocalization (p.primeCompl.map (Ideal.Quotient.mk q))
      (Localization.AtPrime p ⧸ q.map (algebraMap R (Localization.AtPrime p))) :=
    inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ q) p.primeCompl) _)
  IsLocalization.algEquiv (p.primeCompl.map (Ideal.Quotient.mk q)) _ _

/-- Completion commutes with the quotient by the image of an ideal of `R`, for a Noetherian local
`R`-algebra `A`. -/
private noncomputable def completionQuotientAlgEquiv
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsLocalRing A] [IsNoetherianRing A]
    (q : Ideal R) [IsLocalRing (A ⧸ q.map (algebraMap R A))] :
    (AdicCompletion (maximalIdeal A) A ⧸ q.map (algebraMap R (AdicCompletion (maximalIdeal A) A)))
      ≃ₐ[R ⧸ q] AdicCompletion (maximalIdeal (A ⧸ q.map (algebraMap R A)))
        (A ⧸ q.map (algebraMap R A)) :=
  AlgEquiv.ofRingEquiv (f := (Ideal.quotEquivOfEq (by
      rw [ker_adicCompletionMapQuotient, Ideal.map_map, ← IsScalarTower.algebraMap_eq])).trans
    (RingHom.quotientKerEquivOfSurjective (adicCompletionMapQuotient_surjective _))) fun x ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact completionQuotientMap_algebraMap (q.map (algebraMap R A)) (algebraMap R A r)

/-- The completion of `(R / q)ₚ` is the quotient by `q` of the completion of `Rₚ`. -/
private lemma nonempty_completion_quotient_algEquiv
    {R : Type*} [CommRing R] [IsNoetherianRing R] {p q : Ideal R} [p.IsPrime] (hqp : q ≤ p) :
    Nonempty ((AdicCompletion (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) ⧸
        q.map (algebraMap R (AdicCompletion (maximalIdeal (Localization.AtPrime p))
          (Localization.AtPrime p)))) ≃ₐ[R ⧸ q]
      AdicCompletion ((p.map (Ideal.Quotient.mk q)).map (algebraMap (R ⧸ q)
          (Localization (p.primeCompl.map (Ideal.Quotient.mk q)))))
        (Localization (p.primeCompl.map (Ideal.Quotient.mk q)))) := by
  let A := Localization.AtPrime p
  let J := q.map (algebraMap R A)
  have hJ : J ≤ maximalIdeal A :=
    (Ideal.map_mono hqp).trans_eq Localization.AtPrime.map_eq_maximalIdeal
  have := Ideal.Quotient.nontrivial_iff.mpr
    fun h : J = ⊤ ↦ (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (h ▸ hJ))
  have : IsLocalRing (A ⧸ J) := .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let e := quotientLocalizationAlgEquiv p q
  obtain ⟨F⟩ := AdicCompletion.nonempty_algEquiv_of_algEquiv e
    ((p.map (Ideal.Quotient.mk q)).map (algebraMap (R ⧸ q) _)) (maximalIdeal (A ⧸ J)) (by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
        ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map, Ideal.map_map]
      congr 1
      ext r
      exact (e.commutes (Ideal.Quotient.mk q r)).symm)
  exact ⟨(completionQuotientAlgEquiv q).trans F.symm⟩

/-- For primes `q ⊆ p` the formal fibre of `Rₚ` at `q` is the generic formal fibre of
`(R / q)ₚ`. -/
private lemma holds_fiber_iff_quotientCompletion
    {R : Type u} [CommRing R] [IsNoetherianRing R] (P : RingMapProperty.{u, u})
    {p q : Ideal R} [p.IsPrime] [q.IsPrime] (hqp : q ≤ p) :
    P.Holds.{u, u, 0, 0} (algebraMap q.ResidueField (q.Fiber
        (AdicCompletion (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p)))) ↔
      P (Algebra.TensorProduct.includeRight (R := R ⧸ q)
        (A := AdicCompletion ((p.map (Ideal.Quotient.mk q)).map (algebraMap (R ⧸ q)
            (Localization (p.primeCompl.map (Ideal.Quotient.mk q)))))
          (Localization (p.primeCompl.map (Ideal.Quotient.mk q))))
        (B := q.ResidueField)).toRingHom := by
  let C := AdicCompletion (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p)
  obtain ⟨F⟩ := nonempty_completion_quotient_algEquiv hqp
  let E := (Algebra.TensorProduct.cancelBaseChange R (R ⧸ q) q.ResidueField q.ResidueField C).symm
    |>.trans (Algebra.TensorProduct.congr AlgEquiv.refl
      ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor C q).symm.trans F))
  exact (P.holds_congr.{0, 0, u, u, u, u} (RingEquiv.refl _) E.toRingEquiv E.commutes).trans
    ((P.holds_includeRight_iff.{0, 0, u, u, u} (R ⧸ q) _ _).symm.trans (P.holds_iff _))

/-- A Noetherian ring `R` is a `P`-ring if and only if, for all primes `q ⊆ p`, the property `P`
holds for the map from the residue field at `q` to its tensor product over `R / q` with the
completion of `(R / q)ₚ`. -/
@[stacks 0BIS]
theorem propertyRing_iff_quotientCompletion_fibers
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (P : RingMapProperty.{u, u}) :
    IsPRing P R ↔
    (∀ (p q : PrimeSpectrum R) (_hqp : q.asIdeal ≤ p.asIdeal),
      let Q := R ⧸ q.asIdeal
      let S := Localization
        (Submonoid.map (Ideal.Quotient.mk q.asIdeal) p.asIdeal.primeCompl)
      P (Algebra.TensorProduct.includeRight (R := Q)
        (A := AdicCompletion
          ((p.asIdeal.map (Ideal.Quotient.mk q.asIdeal)).map (algebraMap Q S)) S)
        (B := q.asIdeal.ResidueField)).toRingHom) := by
  rw [← isPRingAt_iff_isPRing]
  refine ⟨fun h p q hqp ↦ (holds_fiber_iff_quotientCompletion P hqp).mp <|
    (formalFibersHaveAt_localization_iff.{u, 0, 0} P R p.asIdeal).mp (h.2 p) q hqp,
    fun h ↦ ⟨inferInstance, fun p ↦ (formalFibersHaveAt_localization_iff.{u, 0, 0} P R
      p.asIdeal).mpr fun q hqp ↦ (holds_fiber_iff_quotientCompletion P hqp).mpr (h p q hqp)⟩⟩
