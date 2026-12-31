/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormalFibres/RingMapProperty/QuasiFiniteFormalFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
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
public import Preliminaries.MoreOnAlgebra.FormalFibres.RingMapProperty
public import Preliminaries.Tags.StacksAttribute

/-!
# Formal fibres along quasi-finite ring maps

Let `P` be a property of maps from fields to Noetherian rings that is preserved by finitely
generated extensions of the field and can be checked at the local rings of the target.  Then `P`
passes from the formal fibres of a Noetherian ring to those of an algebra of finite type at the
primes where the algebra is quasi-finite.

## Main results

* `holds_fiber_localization_iff`: the fibres of an algebra over a localization of `R` are its
  fibres over `R`.
* `formalFibersHaveAt_localization_iff`: the formal fibres of `Rₚ` over the primes of `R`.
* `quasiFinite_preserves_formalFiberProperty`: `P` passes along a quasi-finite map to the fibres,
  to the local rings and to `P`-rings.

## References

* [Stacks Project, Tag 0BIT](https://stacks.math.columbia.edu/tag/0BIT)
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

universe u v w x

/-! ### Fibres over a localization -/

/-- Localization does not change the residue field at a prime that survives. -/
private noncomputable def residueFieldAlgEquivOfIsLocalization
    {R L : Type*} [CommRing R] [CommRing L] [Algebra R L] (M : Submonoid R) [IsLocalization M L]
    (q : Ideal L) [q.IsPrime] : (q.under R).ResidueField ≃ₐ[R] q.ResidueField :=
  AlgEquiv.ofBijective (Ideal.ResidueField.mapₐ (q.under R) q (Algebra.ofId R L) rfl)
    ((RingHom.surjectiveOnStalks_of_isLocalization M L).residueFieldMap_bijective _ q rfl)

/-- Let `L` be a localization of `R` and let `C` be an `L`-algebra.  A property holds for the fibre
of `C` at a prime of `L` if and only if it holds for the fibre at the prime of `R` below it. -/
lemma holds_fiber_localization_iff
    (P : RingMapProperty.{max u w, max u w x})
    (R L C : Type u) [CommRing R] [CommRing L] [CommRing C]
    [Algebra R L] [Algebra R C] [Algebra L C] [IsScalarTower R L C]
    (M : Submonoid R) [IsLocalization M L] (q : PrimeSpectrum L) :
    P.Holds.{u, u, w, x} (algebraMap (q.asIdeal.under R).ResidueField
      ((q.asIdeal.under R).Fiber C)) ↔
    P.Holds.{u, u, w, x} (algebraMap q.asIdeal.ResidueField (q.asIdeal.Fiber C)) :=
  P.holds_congr.{w, x, u, u, u, u} (residueFieldAlgEquivOfIsLocalization M q.asIdeal).toRingEquiv
    ((Algebra.TensorProduct.congr (residueFieldAlgEquivOfIsLocalization M q.asIdeal)
      (AlgEquiv.refl : C ≃ₐ[R] C)).toRingEquiv.trans
      (IsLocalization.algebraTensorEquiv M L q.asIdeal.ResidueField C).symm.toRingEquiv)
    fun _ ↦ rfl

/-- The formal fibres of `Rₚ` have a property if and only if it holds for the fibres of the
completion of `Rₚ` over the primes of `R` that are contained in `p`. -/
lemma formalFibersHaveAt_localization_iff
    (P : RingMapProperty.{max u w, max u w x})
    (R : Type u) [CommRing R] (p : Ideal R) [p.IsPrime] :
    FormalFibersHaveAt.{u, w, x} P (Localization.AtPrime p) ↔
      ∀ q : PrimeSpectrum R, q.asIdeal ≤ p →
        P.Holds.{u, u, w, x} (algebraMap q.asIdeal.ResidueField (q.asIdeal.Fiber
          (AdicCompletion (maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p)))) := by
  let L := Localization.AtPrime p
  let e := IsLocalization.AtPrime.primeSpectrumOrderIso L p
  have key (ql : PrimeSpectrum L) := (P.holds_includeRight_iff.{w, x, u, u, u} L
    (AdicCompletion (maximalIdeal L) L) ql.asIdeal.ResidueField).trans
      (holds_fiber_localization_iff.{u, w, x} P R L _ p.primeCompl ql).symm
  refine ⟨fun h q hq ↦ ?_, fun h ql ↦ (key ql).mpr (h (e ql).val (e ql).property)⟩
  obtain ⟨ql, hql⟩ := e.surjective ⟨q, hq⟩
  obtain rfl : (e ql).val = q := congrArg Subtype.val hql
  exact (key ql).mp (h ql)

/-! ### Extensions of the residue field and factors of the fibre -/

/-- A property of maps out of fields that can be checked at the local rings of the target passes to
a localization of the target. -/
private lemma property_of_isLocalization
    (P : RingMapProperty.{u, v})
    (hlocal : ∀ (k : Type u) (A : Type v) [Field k] [CommRing A] [Algebra k A]
      [IsNoetherianRing A],
      (∀ q : PrimeSpectrum A, P (algebraMap k (Localization.AtPrime q.asIdeal))) ↔
        P (algebraMap k A))
    (k : Type u) (A B : Type v) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    (M : Submonoid A) [IsLocalization M B] (h : P (algebraMap k A)) :
    P (algebraMap k B) := by
  refine (hlocal k B).mp fun q ↦ ?_
  let p : PrimeSpectrum A := ⟨q.asIdeal.comap (algebraMap A B), inferInstance⟩
  have : IsLocalization.AtPrime (Localization.AtPrime q.asIdeal) p.asIdeal :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime q.asIdeal) q.asIdeal
  let e := (IsLocalization.algEquiv p.asIdeal.primeCompl
    (Localization.AtPrime p.asIdeal) (Localization.AtPrime q.asIdeal)).restrictScalars k
  exact e.toAlgHom.comp_algebraMap ▸ P.respectsIso.1 _ e.toRingEquiv ((hlocal k A).mpr h p)

/-- A tensor product `A ⊗[R] B` is Noetherian when `A` is essentially of finite type over `R`
and `B` is Noetherian. -/
lemma DCAG.FormalFibres.isNoetherianRing_tensorProduct_right
    (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.EssFiniteType R A] [IsNoetherianRing B] :
    IsNoetherianRing (A ⊗[R] B) :=
  have := Algebra.EssFiniteType.isNoetherianRing B (B ⊗[R] A)
  isNoetherianRing_of_ringEquiv (B ⊗[R] A) (Algebra.TensorProduct.comm R B A).toRingEquiv

attribute [local instance] ULift.algebra'

section

variable (P : RingMapProperty.{max u v w, max u v w x})

/-- If the property holds for `k → A × B`, it holds for `k → A`. -/
private lemma holds_prod_fst
    (hlocal : ∀ (k : Type (max u v w)) (A : Type (max u v w x))
      [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A],
      (∀ q : PrimeSpectrum A,
        P (algebraMap k (Localization.AtPrime q.asIdeal))) ↔ P (algebraMap k A))
    (k A : Type v) (B : Type (max u v)) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [IsNoetherianRing (A × B)]
    (h : P.Holds.{v, max u v, w, x} (algebraMap k (A × B))) :
    P.Holds.{v, v, max u w, x} (algebraMap k A) := by
  let k' := ULift.{max u v w} k
  let A' := ULift.{max u v w x} A
  let B' := ULift.{max u v w x} B
  have : IsNoetherianRing (A' × B') := isNoetherianRing_of_ringEquiv (A × B)
    (RingEquiv.prodCongr ULift.ringEquiv.symm ULift.ringEquiv.symm)
  have : IsNoetherianRing A' := isNoetherianRing_of_surjective (A' × B') A'
    (RingHom.fst A' B') Prod.fst_surjective
  have hh : P (algebraMap k' (A' × B')) := P.respectsIso.1 _
    (ULift.ringEquiv.trans (RingEquiv.prodCongr ULift.ringEquiv.symm ULift.ringEquiv.symm) :
      ULift.{max u v w x} (A × B) ≃+* A' × B') h
  let : Algebra (A' × B') A' := (RingHom.fst A' B').toAlgebra
  have : IsScalarTower k' (A' × B') A' := .of_algebraMap_eq' rfl
  exact property_of_isLocalization P hlocal k' (A' × B') A' (Submonoid.powers (1, 0)) hh

variable (hbaseChange : ∀ (k K : Type (max u v w)) (A : Type (max u v w x))
      [Field k] [Field K] [CommRing A]
      [Algebra k K] [Algebra k A] [IsNoetherianRing A] [Algebra.EssFiniteType k K]
      [IsNoetherianRing (A ⊗[k] K)],
      P (algebraMap k A) →
        P (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := K)).toRingHom)

include hbaseChange

/-- If the property holds for `k → A`, it holds for `K → K ⊗[k] A`, for `K` a finitely generated
extension of `k`. -/
private lemma holds_baseChange
    (k A : Type u) (K : Type v) [Field k] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [IsNoetherianRing A] [Algebra.EssFiniteType k K]
    (h : P.Holds.{u, u, max v w, x} (algebraMap k A)) :
    P.Holds.{v, max u v, w, x} (algebraMap K (K ⊗[k] A)) := by
  let k' := ULift.{max u v w} k
  let K' := ULift.{max u v w} K
  let A' := ULift.{max u v w x} A
  have : IsNoetherianRing A' := isNoetherianRing_of_ringEquiv A ULift.ringEquiv.symm
  have : Algebra.EssFiniteType k K' :=
    .of_surjective (ULift.algEquiv.symm : K ≃ₐ[k] K').toAlgHom ULift.ringEquiv.symm.surjective
  have : Algebra.FiniteType k' k := .of_surjective (Algebra.ofId k' k) ULift.down_surjective
  have : IsScalarTower k' k K' := .of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType k' K' := .comp k' k K'
  have : IsNoetherianRing (K' ⊗[k'] A') :=
    DCAG.FormalFibres.isNoetherianRing_tensorProduct_right k' K' A'
  have : IsNoetherianRing (A' ⊗[k'] K') := isNoetherianRing_of_ringEquiv (K' ⊗[k'] A')
    (Algebra.TensorProduct.comm k' K' A').toRingEquiv
  exact P.respectsIso.1 _ ((Algebra.TensorProduct.comm k' A' K').toRingEquiv.trans
    (Algebra.TensorProduct.uliftEquiv k k K A).symm.toRingEquiv) (hbaseChange k' K' A' h)

/-- The property passes from the fibre of an `R`-algebra `C` at `q'.under R` to the fibre of
`S ⊗[R] C` at `q'`. -/
private lemma holds_fiber_baseChange
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (C : Type u) [CommRing C] [Algebra R C] [IsNoetherianRing C] (q' : Ideal S) [q'.IsPrime]
    (h : P.Holds.{u, u, max v w, x} (algebraMap (q'.under R).ResidueField
      ((q'.under R).Fiber C))) :
    P.Holds.{v, max u v, w, x} (algebraMap q'.ResidueField (q'.Fiber (S ⊗[R] C))) := by
  let q := q'.under R
  let k := q.ResidueField
  let K := q'.ResidueField
  let := Localization.AtPrime.algebraOfLiesOver q q'
  have : Algebra.EssFiniteType R K := .comp R S K
  have : IsNoetherianRing (k ⊗[R] C) :=
    DCAG.FormalFibres.isNoetherianRing_tensorProduct_right R k C
  exact (P.holds_congr.{w, x, v, max u v, v, max u v} (RingEquiv.refl K)
    ((Algebra.TensorProduct.cancelBaseChange R k K K C).trans
      (Algebra.TensorProduct.cancelBaseChange R S K K C).symm).toRingEquiv
    (AlgEquiv.commutes _)).mp (holds_baseChange P hbaseChange k (k ⊗[R] C) K h)

variable (hlocal : ∀ (k : Type (max u v w)) (A : Type (max u v w x))
      [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A],
      (∀ q : PrimeSpectrum A,
        P (algebraMap k (Localization.AtPrime q.asIdeal))) ↔ P (algebraMap k A))

include hlocal

/-- If `S ⊗[R] C` is a product of `S`-algebras, the property passes from the fibre of `C` at
`q'.under R` to the fibre of the first factor at `q'`. -/
private lemma holds_fiber_of_algEquiv_prod
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (C : Type u) [CommRing C] [Algebra R C] [IsNoetherianRing C] (q' : Ideal S) [q'.IsPrime]
    (D : Type v) (B : Type (max u v)) [CommRing D] [CommRing B] [Algebra S D] [Algebra S B]
    (E : S ⊗[R] C ≃ₐ[S] D × B)
    (h : P.Holds.{u, u, max v w, x} (algebraMap (q'.under R).ResidueField
      ((q'.under R).Fiber C))) :
    P.Holds.{v, v, max u w, x} (algebraMap q'.ResidueField (q'.Fiber D)) := by
  let K := q'.ResidueField
  let F : K ⊗[S] (S ⊗[R] C) ≃ₐ[K] (K ⊗[S] D) × (K ⊗[S] B) :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) E).trans
      (Algebra.TensorProduct.prodRight S K K D B)
  have : IsNoetherianRing (S ⊗[R] C) :=
    DCAG.FormalFibres.isNoetherianRing_tensorProduct_right R S C
  have : IsNoetherianRing (K ⊗[S] (S ⊗[R] C)) :=
    DCAG.FormalFibres.isNoetherianRing_tensorProduct_right S K (S ⊗[R] C)
  have : IsNoetherianRing ((K ⊗[S] D) × (K ⊗[S] B)) := isNoetherianRing_of_ringEquiv _ F.toRingEquiv
  exact holds_prod_fst.{u, v, w, x} P hlocal K (K ⊗[S] D) (K ⊗[S] B)
    ((P.holds_congr.{w, x, v, max u v, v, max u v} (RingEquiv.refl K) F.toRingEquiv
      F.commutes).mp (holds_fiber_baseChange P hbaseChange C q' h))

private lemma holds_fiber_of_quasiFiniteAt
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [Algebra.FiniteType R S]
    (q' p' : Ideal S) [q'.IsPrime] [p'.IsPrime] [Algebra.QuasiFiniteAt R p']
    (h : P.Holds.{u, u, max v w, x} (algebraMap (q'.under R).ResidueField
      ((q'.under R).Fiber (AdicCompletion (maximalIdeal (Localization.AtPrime (p'.under R)))
        (Localization.AtPrime (p'.under R)))))) :
    P.Holds.{v, v, max u w, x} (algebraMap q'.ResidueField (q'.Fiber
      (AdicCompletion (maximalIdeal (Localization.AtPrime p')) (Localization.AtPrime p')))) := by
  obtain ⟨e, _, ⟨E⟩⟩ := AdicCompletion.exists_isIdempotentElem_nonempty_algEquiv_prod_quotient
    (p'.under R) p' (Localization.AtPrime (p'.under R)) (Localization.AtPrime p')
  have := AdicCompletion.isNoetherianRing (maximalIdeal (Localization.AtPrime (p'.under R)))
  exact holds_fiber_of_algEquiv_prod P hbaseChange hlocal _ q' _ _ E h

private lemma formalFibersHaveAt_of_quasiFiniteAt
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [Algebra.FiniteType R S]
    (p' : Ideal S) [p'.IsPrime] [Algebra.QuasiFiniteAt R p']
    (h : FormalFibersHaveAt.{u, max v w, x} P (Localization.AtPrime (p'.under R))) :
    FormalFibersHaveAt.{v, max u w, x} P (Localization.AtPrime p') :=
  (formalFibersHaveAt_localization_iff.{v, max u w, x} P S p').mpr fun q' hq' ↦
    holds_fiber_of_quasiFiniteAt.{u, v, w, x} P hbaseChange hlocal (R := R) q'.asIdeal p' <|
      (formalFibersHaveAt_localization_iff.{u, max v w, x} P R (p'.under R)).mp h
        ⟨q'.asIdeal.under R, inferInstance⟩ (Ideal.comap_mono hq')

end

/-- Let `R → S` be a map of finite type of Noetherian rings that is quasi-finite at the prime `p'`,
let `q' ⊆ p'` be a prime, and let `P` be a property of maps from fields to Noetherian rings that is
preserved by finitely generated extensions of the field and can be checked at the local rings of
the target.  Then `P` passes from the formal fibre of `R` at the primes below to that of `S` at
`q' ⊆ p'`, and from the formal fibres of the local ring below to those of `S` at `p'`.  If `R` is a
`P`-ring and `S` is quasi-finite over `R`, then `S` is a `P`-ring. -/
@[stacks 0BIT]
theorem quasiFinite_preserves_formalFiberProperty
    (P : RingMapProperty.{max u v w, max u v w x})
    (hbaseChange : ∀ (k K : Type (max u v w)) (A : Type (max u v w x))
      [Field k] [Field K] [CommRing A]
      [Algebra k K] [Algebra k A] [IsNoetherianRing A] [Algebra.EssFiniteType k K]
      [IsNoetherianRing (A ⊗[k] K)],
      P (algebraMap k A) →
        P (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := K)).toRingHom)
    (hlocal : ∀ (k : Type (max u v w)) (A : Type (max u v w x))
      [Field k] [CommRing A] [Algebra k A]
      [IsNoetherianRing A],
      (∀ q : PrimeSpectrum A,
        P (algebraMap k (Localization.AtPrime q.asIdeal))) ↔ P (algebraMap k A))
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Algebra.FiniteType R S]
    (q' p' : Ideal S) [q'.IsPrime] [p'.IsPrime] (_hq'p' : q' ≤ p')
    [Algebra.QuasiFiniteAt R p'] :
    (P.Holds.{u, u, max v w, x} (Algebra.TensorProduct.includeRight (R := R)
        (A := AdicCompletion (maximalIdeal (Localization.AtPrime (Ideal.under R p')))
          (Localization.AtPrime (Ideal.under R p')))
        (B := (Ideal.under R q').ResidueField)).toRingHom →
      P.Holds.{v, v, max u w, x} (Algebra.TensorProduct.includeRight (R := S)
        (A := AdicCompletion (maximalIdeal (Localization.AtPrime p'))
          (Localization.AtPrime p')) (B := q'.ResidueField)).toRingHom) ∧
    (FormalFibersHaveAt.{u, max v w, x} P
        (Localization.AtPrime (Ideal.under R p')) →
      FormalFibersHaveAt.{v, max u w, x} P (Localization.AtPrime p')) ∧
    (Algebra.QuasiFinite R S → IsPRingAt.{u, max v w, x} P R →
      IsPRingAt.{v, max u w, x} P S) := by
  refine ⟨fun h ↦ ?_,
    formalFibersHaveAt_of_quasiFiniteAt.{u, v, w, x} P hbaseChange hlocal (R := R) p',
    fun _ hR ↦ ⟨inferInstance, fun p ↦
      formalFibersHaveAt_of_quasiFiniteAt.{u, v, w, x} P hbaseChange hlocal (R := R) p.asIdeal
        (hR.2 ⟨p.asIdeal.under R, inferInstance⟩)⟩⟩
  exact (P.holds_includeRight_iff.{max u w, x, v, v, v} S _ _).mpr <|
    holds_fiber_of_quasiFiniteAt.{u, v, w, x} P hbaseChange hlocal (R := R) q' p' <|
      (P.holds_includeRight_iff.{max v w, x, u, u, u} R _ _).mp h
