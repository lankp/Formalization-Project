/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Artinian/FiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.Krull
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Profinite
public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import Mathlib.RingTheory.Finiteness.NilpotentKer
import Preliminaries.Topology.Dimension.DimensionLEOne
import Preliminaries.Tags.EgaSgaAttribute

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

@[expose] public section

namespace DCAG.Artinian.IsolatedPoint

open PrimeSpectrum TopologicalSpace

section Topology

variable {X : Type*} [TopologicalSpace X]

private instance nonempty_irreducibleCloseds [Nonempty X] : Nonempty (IrreducibleCloseds X) :=
  ⟨closure {Classical.arbitrary X}, isIrreducible_singleton.closure, isClosed_closure⟩

/-- A nonempty subsingleton space has Krull dimension `0`: its only irreducible closed subset is
the whole space. -/
private lemma topologicalKrullDim_eq_zero_of_subsingleton [Nonempty X] [Subsingleton X] :
    topologicalKrullDim X = 0 :=
  haveI : Subsingleton (IrreducibleCloseds X) := ⟨fun T T' ↦ IrreducibleCloseds.ext <| by
    have h : ∀ s : Set X, s.Nonempty → s = Set.univ := fun s ⟨y, hy⟩ ↦
      Set.eq_univ_of_forall fun x ↦ Subsingleton.elim y x ▸ hy
    rw [h _ T.isIrreducible.nonempty, h _ T'.isIrreducible.nonempty]⟩
  Order.krullDim_eq_zero

/-- An isolated point is a point at which the space has dimension `0`. -/
private lemma topologicalKrullDimAt_eq_zero_of_isOpen_singleton (x : X) (h : IsOpen {x}) :
    topologicalKrullDimAt X x = 0 := by
  obtain ⟨⟨U, hxU, hU, hdim⟩, hle⟩ := topologicalKrullDimAt_isLeast X x
  refine le_antisymm ?_ ?_
  · have : Nonempty ↥({x} : Set X) := ⟨⟨x, rfl⟩⟩
    have : Subsingleton ↥({x} : Set X) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
    exact (hle ⟨{x}, rfl, h, rfl⟩).trans topologicalKrullDim_eq_zero_of_subsingleton.le
  · have : Nonempty ↥U := ⟨⟨x, hxU⟩⟩
    exact hdim ▸ Order.krullDim_nonneg

/-- A point at which a `T0` Jacobson space has Krull dimension `0` is a closed point, and it is
minimal for specialization. The dimension is attained on some open neighbourhood `U` of the
point, on which the specialization order is therefore trivial; every generalization of the point
lies in `U` because `U` is open, and `U` meets the closure of the point in a nonempty locally
closed set, which contains a closed point of the ambient space. -/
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

/-- A prime of height `0` whose residue field is finite over `k` has a local ring finite over
`k`: the maximal ideal of `S_𝔮` is its nilradical, and it is finitely generated because `S`, and
hence `S_𝔮`, is noetherian. -/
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

/-- The six conditions of Stacks 00PJ and the product decomposition, for an arbitrary model `Sq`
of the local ring `S_𝔮` (any `S`-algebra with `IsLocalization.AtPrime Sq 𝔮` and a compatible
`k`-algebra structure), over an artinian ring `k`: `𝔮` is an isolated point of `Spec S`; `Sq` is
finite over `k`; `D(g) = {𝔮}` for some `g ∉ 𝔮`; `Spec S` has dimension `0` at `𝔮`; `𝔮` is a
closed point and `𝔮.height = 0`; the residue field `κ(𝔮)` is finite over `k` and
`𝔮.height = 0`. In that case `S = Sq × S'` for a finite type `k`-algebra `S'`, compatibly with
the localization map. The tagged statement, with `S_𝔮 = Localization.AtPrime 𝔮`,
`dim S_𝔮 = ringKrullDim S_𝔮` and the closing assertion `S_𝔮 = S_g`, is
`PrimeSpectrum.isOpen_singleton_tfae_localizationAtPrime_of_finiteType`. -/
@[ega "0 14.1.10" "(1)⇔(4), Spec f.t. alg",
  ega "II 6.2.2" "affine, base a field"]
public theorem _root_.PrimeSpectrum.isOpen_singleton_tfae_and_exists_algEquiv_prod_of_finiteType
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
  refine ⟨?_, ?_⟩
  · tfae_have 1 → 2 := fun h ↦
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
        intro x y hyx hx
        simp only [Set.mem_singleton_iff] at hx ⊢
        subst hx
        exact le_antisymm ((PrimeSpectrum.le_iff_specializes y _).mpr hyx)
          (hmin ((PrimeSpectrum.le_iff_specializes y _).mpr hyx))
      have H := (PrimeSpectrum.isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing
        (⟨𝔮, ‹_›⟩ : PrimeSpectrum S)).out 3 1
      exact H.mp ⟨hc, hst⟩
    tfae_have 1 → 6 := fun h ↦
      ⟨finite_residueField_of_finite k 𝔮 Sq (tfae_1_to_2 h), (tfae_4_to_5 (tfae_1_to_4 h)).2⟩
    tfae_have 6 → 2 := fun ⟨h₁, h₂⟩ ↦ finite_of_finite_residueField k 𝔮 Sq h₁ h₂
    tfae_finish
  · intro h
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

end DCAG.Artinian.IsolatedPoint

end

@[expose] public section

namespace PrimeSpectrum

end PrimeSpectrum

end

