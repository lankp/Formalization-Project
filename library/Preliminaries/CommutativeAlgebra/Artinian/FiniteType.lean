/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Artinian/FiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Finiteness.NilpotentKer
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Topology.Dimension.Krull
import Preliminaries.Topology.Dimension.DimensionLEOne

/-!
# Algebras of finite type over an Artinian ring

## Main results

* `PrimeSpectrum.isOpen_singleton_tfae_and_exists_algEquiv_prod_of_finiteType`: six equivalent
  conditions for a point of `Spec S` to be isolated, and the splitting `S ≅ S_𝔮 × S'` at such a
  point.

## References

* [Stacks Project, Tag 00PJ](https://stacks.math.columbia.edu/tag/00PJ)
-/

@[expose] public section

universe u v w

namespace DCAG.Artinian.IsolatedPoint

open PrimeSpectrum TopologicalSpace

section Topology

variable {X : Type*} [TopologicalSpace X]

private instance nonempty_irreducibleCloseds [Nonempty X] : Nonempty (IrreducibleCloseds X) :=
  ⟨closure {Classical.arbitrary X}, isIrreducible_singleton.closure, isClosed_closure⟩

/-- An isolated point is a point at which the space has dimension `0`. -/
private lemma topologicalKrullDimAt_eq_zero_of_isOpen_singleton (x : X) (h : IsOpen {x}) :
    topologicalKrullDimAt X x = 0 := by
  obtain ⟨⟨U, hxU, hU, hdim⟩, hle⟩ := topologicalKrullDimAt_isLeast X x
  refine le_antisymm ?_ ?_
  · have : Nonempty ↥({x} : Set X) := ⟨⟨x, rfl⟩⟩
    have : Subsingleton ↥({x} : Set X) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
    exact (hle ⟨{x}, rfl, h, rfl⟩).trans topologicalKrullDim_eq_zero_of_discreteTopology_nonempty.le
  · have : Nonempty ↥U := ⟨⟨x, hxU⟩⟩
    exact hdim ▸ Order.krullDim_nonneg

/-- A point of a `T0` Jacobson space at which the space has dimension `0` is closed and has no
proper generalization. -/
private theorem isClosed_singleton_and_forall_specializes_of_topologicalKrullDimAt_le_zero
    [T0Space X] [JacobsonSpace X] (x : X) (h : topologicalKrullDimAt X x ≤ 0) :
    IsClosed {x} ∧ ∀ y, y ⤳ x → y = x := by
  obtain ⟨⟨U, hxU, hU, hdim⟩, -⟩ := topologicalKrullDimAt_isLeast X x
  have hU0 : topologicalKrullDim ↥U ≤ 0 := hdim ▸ h
  have key : ∀ y ∈ U, ∀ z ∈ U, y ⤳ z → y = z := fun y hy z hz hyz ↦
    congrArg Subtype.val
      (DCAG.Topology.Dimension.eq_of_specializes_of_topologicalKrullDim_le_zero hU0
      (X := ↥U) (x := ⟨y, hy⟩) (y := ⟨z, hz⟩)
      (Topology.IsInducing.subtypeVal.specializes_iff.mp hyz))
  have hgen : ∀ y, y ⤳ x → y ∈ U := fun y hy ↦ by
    by_contra hyU
    exact absurd hxU (hU.isClosed_compl.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hyU) (specializes_iff_mem_closure.mp hy))
  refine ⟨?_, fun y hy ↦ key y (hgen y hy) x hxU hy⟩
  obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := jacobsonSpace_iff_locallyClosed.mp ‹_› (closure {x} ∩ U)
    ⟨x, subset_closure rfl, hxU⟩ ⟨U, closure {x}, hU, isClosed_closure, Set.inter_comm _ _⟩
  exact key x hxU z hz2 (specializes_iff_mem_closure.mpr hz1) ▸ mem_closedPoints_iff.mp hz3

end Topology

section Algebra

variable (k : Type*) {S : Type*} [CommRing k] [CommRing S] [Algebra k S] (𝔮 : Ideal S)
  [𝔮.IsPrime] (Sq : Type*) [CommRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq 𝔮]
  [Algebra k Sq] [IsScalarTower k S Sq]

/-- Any model `Sq` of the local ring of `S` at `𝔮` is `k`-algebra isomorphic to
`Localization.AtPrime 𝔮`. -/
private noncomputable def localizationAtPrimeAlgEquiv : Localization.AtPrime 𝔮 ≃ₐ[k] Sq :=
  (IsLocalization.algEquiv 𝔮.primeCompl (Localization.AtPrime 𝔮) Sq).restrictScalars k

/-- Any model of the local ring at `𝔮` is finite over `k` exactly when `Localization.AtPrime 𝔮`
is. -/
private lemma finite_iff_finite_localizationAtPrime :
    Module.Finite k Sq ↔ Module.Finite k (Localization.AtPrime 𝔮) := by
  constructor
  · intro h
    exact .of_surjective (localizationAtPrimeAlgEquiv k 𝔮 Sq).symm.toLinearMap
      (localizationAtPrimeAlgEquiv k 𝔮 Sq).symm.surjective
  · intro h
    exact .of_surjective (localizationAtPrimeAlgEquiv k 𝔮 Sq).toLinearMap
      (localizationAtPrimeAlgEquiv k 𝔮 Sq).surjective

/-- Over an artinian base, `S_𝔮` being finite is quasi-finiteness of `S` at `𝔮`. -/
private lemma finite_iff_quasiFiniteAt [IsArtinianRing k] :
    Module.Finite k Sq ↔ Algebra.QuasiFiniteAt k 𝔮 :=
  (finite_iff_finite_localizationAtPrime k 𝔮 Sq).trans
    Algebra.QuasiFinite.iff_of_isArtinianRing.symm

/-- The residue field at `𝔮` is a quotient of the local ring at `𝔮`. -/
private lemma finite_residueField_of_finite (h : Module.Finite k Sq) :
    Module.Finite k 𝔮.ResidueField := by
  have : Module.Finite k (Localization.AtPrime 𝔮) :=
    (finite_iff_finite_localizationAtPrime k 𝔮 Sq).mp h
  exact .of_surjective
    (IsScalarTower.toAlgHom k (Localization.AtPrime 𝔮) 𝔮.ResidueField).toLinearMap
    Ideal.Quotient.mk_surjective

/-- Let `𝔮` be a prime of height `0` whose residue field is finite over `k`. Then `S_𝔮` is finite
over `k`. -/
private lemma finite_of_finite_residueField [IsNoetherianRing S]
    (h : Module.Finite k 𝔮.ResidueField) (hht : 𝔮.height = 0) : Module.Finite k Sq := by
  rw [finite_iff_finite_localizationAtPrime k 𝔮 Sq]
  have : Ring.KrullDimLE 0 (Localization.AtPrime 𝔮) := Ring.krullDimLE_iff.mpr (by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height 𝔮 (Localization.AtPrime 𝔮), hht]; rfl)
  refine Module.finite_of_surjective_of_ker_le_nilradical
    (IsScalarTower.toAlgHom k (Localization.AtPrime 𝔮) 𝔮.ResidueField)
    Ideal.Quotient.mk_surjective ?_ (IsNoetherian.noetherian _)
  rw [Ring.KrullDimLE.nilradical_eq_maximalIdeal]
  intro x hx
  have hx' : algebraMap (Localization.AtPrime 𝔮) 𝔮.ResidueField x = 0 := hx
  rwa [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff] at hx'

end Algebra

/-- If `𝔮` is an isolated point of `Spec S`, then `S_𝔮` is a direct factor of `S`. -/
private lemma exists_algEquiv_prod_of_isOpen_singleton {k : Type u} {S : Type v} [CommRing k]
    [IsArtinianRing k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (𝔮 : Ideal S)
    [𝔮.IsPrime] (Sq : Type w) [CommRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq 𝔮]
    [Algebra k Sq] [IsScalarTower k S Sq] (h : IsOpen {(⟨𝔮, ‹_›⟩ : PrimeSpectrum S)}) :
    ∃ (S' : Type v) (_ : CommRing S') (_ : Algebra k S'), Algebra.FiniteType k S' ∧
      ∃ e : S ≃ₐ[k] Sq × S', ∀ x, (e x).1 = algebraMap S Sq x := by
  have : Algebra.QuasiFiniteAt k 𝔮 := Algebra.QuasiFiniteAt.of_isOpen_singleton ⟨𝔮, ‹_›⟩ h
  obtain ⟨e, he, hb⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    (Algebra.QuasiFiniteAt.isClopen_singleton (R := k) (⟨𝔮, ‹_›⟩ : PrimeSpectrum S))
  have : IsLocalization.Away e (S ⧸ Ideal.span {1 - e}) :=
    IsLocalization.Away.quotient_of_isIdempotentElem he
  have : IsLocalization.AtPrime (S ⧸ Ideal.span {1 - e}) 𝔮 :=
    (PrimeSpectrum.isLocalization_away_iff_atPrime_of_basicOpen_eq_singleton
      (p := (⟨𝔮, ‹_›⟩ : PrimeSpectrum S)) hb.symm).mp ‹_›
  refine ⟨S ⧸ Ideal.span {e}, inferInstance, inferInstance, inferInstance,
    (AlgEquiv.prodQuotientOfIsIdempotentElem k he.one_sub he (by ring)
        (by rw [sub_mul, one_mul, he.eq, sub_self])).trans
      (AlgEquiv.prodCongr ((IsLocalization.algEquiv 𝔮.primeCompl
        (S ⧸ Ideal.span {1 - e}) Sq).restrictScalars k) AlgEquiv.refl), fun x ↦ ?_⟩
  rw [AlgEquiv.trans_apply, AlgEquiv.prodQuotientOfIsIdempotentElem_apply]
  exact (IsLocalization.algEquiv 𝔮.primeCompl (S ⧸ Ideal.span {1 - e}) Sq).commutes x

/-- Let `S` be an algebra of finite type over an Artinian ring `k`, and `𝔮` a prime of `S`. The
following are equivalent: `𝔮` is an isolated point of `Spec S`; `S_𝔮` is finite over `k`;
`D(g) = {𝔮}` for some `g ∉ 𝔮`; `Spec S` has dimension `0` at `𝔮`; `𝔮` is closed of height `0`;
`κ(𝔮)` is finite over `k` and `𝔮` has height `0`. Then `S ≃ S_𝔮 × S'` with `S'` of finite type over
`k`. -/
@[ega "0 14.1.10" "(1)⇔(4), Spec f.t. alg",
  ega "II 6.2.2" "affine, base a field"]
theorem _root_.PrimeSpectrum.isOpen_singleton_tfae_and_exists_algEquiv_prod_of_finiteType
    (k : Type u)
    {S : Type v} [CommRing k] [IsArtinianRing k] [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] (𝔮 : Ideal S) [𝔮.IsPrime] (Sq : Type w) [CommRing Sq]
    [Algebra S Sq] [IsLocalization.AtPrime Sq 𝔮] [Algebra k Sq] [IsScalarTower k S Sq] :
    List.TFAE
        [IsOpen {(⟨𝔮, ‹_›⟩ : PrimeSpectrum S)},
          Module.Finite k Sq,
          ∃ g ∉ 𝔮, (basicOpen g : Set (PrimeSpectrum S)) = {⟨𝔮, ‹_›⟩},
          topologicalKrullDimAt (PrimeSpectrum S) ⟨𝔮, ‹_›⟩ = 0,
          IsClosed {(⟨𝔮, ‹_›⟩ : PrimeSpectrum S)} ∧ 𝔮.height = 0,
          Module.Finite k 𝔮.ResidueField ∧ 𝔮.height = 0] ∧
      (IsOpen {(⟨𝔮, ‹_›⟩ : PrimeSpectrum S)} →
        ∃ (S' : Type v) (_ : CommRing S') (_ : Algebra k S'), Algebra.FiniteType k S' ∧
          ∃ e : S ≃ₐ[k] Sq × S', ∀ x, (e x).1 = algebraMap S Sq x) := by
  have : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := k)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  refine ⟨?_, exists_algEquiv_prod_of_isOpen_singleton 𝔮 Sq⟩
  tfae_have 1 → 2 := fun h ↦
    (finite_iff_quasiFiniteAt k 𝔮 Sq).mpr (Algebra.QuasiFiniteAt.of_isOpen_singleton ⟨𝔮, ‹_›⟩ h)
  tfae_have 2 → 3 := fun h ↦
    have := (finite_iff_quasiFiniteAt k 𝔮 Sq).mp h
    Algebra.QuasiFiniteAt.exists_basicOpen_eq_singleton (R := k) 𝔮
  tfae_have 3 → 1 := fun ⟨g, _, hg⟩ ↦ hg ▸ (basicOpen g).isOpen
  tfae_have 1 → 4 := fun h ↦ topologicalKrullDimAt_eq_zero_of_isOpen_singleton _ h
  tfae_have 4 → 5 := fun h ↦ by
    obtain ⟨hc, hgen⟩ :=
      isClosed_singleton_and_forall_specializes_of_topologicalKrullDimAt_le_zero _ h.le
    refine ⟨hc, Ideal.height_eq_zero_iff.mpr
      ((PrimeSpectrum.isMin_iff (x := (⟨𝔮, ‹_›⟩ : PrimeSpectrum S))).mp fun b hb ↦ ?_)⟩
    exact le_of_eq (hgen b ((PrimeSpectrum.le_iff_specializes b _).mp hb)).symm
  tfae_have 5 → 1 := fun ⟨hc, hht⟩ ↦ by
    have hmin : IsMin (⟨𝔮, ‹_›⟩ : PrimeSpectrum S) :=
      PrimeSpectrum.isMin_iff.mpr (Ideal.height_eq_zero_iff.mp hht)
    have hst : StableUnderGeneralization {(⟨𝔮, ‹_›⟩ : PrimeSpectrum S)} := by
      rintro _ y hyx rfl
      exact hmin.eq_of_le ((PrimeSpectrum.le_iff_specializes y _).mpr hyx)
    have H := (PrimeSpectrum.isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing
      (⟨𝔮, ‹_›⟩ : PrimeSpectrum S)).out 3 1
    exact H.mp ⟨hc, hst⟩
  tfae_have 1 → 6 := fun h ↦
    ⟨finite_residueField_of_finite k 𝔮 Sq (tfae_1_to_2 h), (tfae_4_to_5 (tfae_1_to_4 h)).2⟩
  tfae_have 6 → 2 := fun ⟨h₁, h₂⟩ ↦ finite_of_finite_residueField k 𝔮 Sq h₁ h₂
  tfae_finish

end DCAG.Artinian.IsolatedPoint
