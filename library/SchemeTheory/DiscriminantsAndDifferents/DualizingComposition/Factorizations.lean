/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/DualizingComposition/Factorizations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleChange
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationRefinement
public import Mathlib.Algebra.Lie.OfAssociative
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.ZariskisMainTheorem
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Topology.Dimension.Krull

/-!
# Finite-open factorizations of a composite quasi-finite algebra

To compose relative dualizing modules along `A → B → C` one needs a finite-open factorization
of `C` over the intermediate algebra of a chosen factorization of `B` over `A`. This file
produces one, together with the facts about a single finite-open factorization that make it
possible: the target is of finite type and quasi-finite over the intermediate algebra, so
Zariski's main theorem applies again.

The common mechanism is that the distinguished opens of the target coming from elements of the
intermediate algebra cover it, and on each of them the structure map is an away localization.
Both finite type and quasi-finiteness are local in that sense.

## Main definitions

* `DCAG.Discriminant.dualizingModule.factorizationTargetCover` is the covering family of
  elements of the target.

## Main results

* `DCAG.Discriminant.dualizingModule.finiteType_of_finiteOpenFactorization` and
  `DCAG.Discriminant.dualizingModule.quasiFinite_of_finiteOpenFactorization`: the target of a
  finite-open factorization is of finite type and quasi-finite over the intermediate algebra.

## Implementation notes

`canonicalFactorization` is extracted from `quasiFinite_exists_finite_subalgebra` by
`Classical.choose`, so two finite-open factorizations of the same algebra give the same
canonical one definitionally. That is what lets the composition map be defined without
reference to the factorizations it is built from.

## References

* [Stacks Project, Tag 0BT4](https://stacks.math.columbia.edu/tag/0BT4)
-/

@[expose] public section

open scoped TensorProduct

universe u v w x y

namespace DCAG.Discriminant

namespace dualizingModule

/-- The elements of the target that generate a distinguished open contained in the image
of the spectrum of the intermediate algebra. These cover the target. -/
def factorizationTargetCover {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, w} A B) : Set B :=
  {b | ∃ g : F.middle,
    (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum F.middle)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap F.middle B)) ∧
    algebraMap F.middle B g = b}

/-- The distinguished opens coming from the intermediate algebra cover the spectrum of the
target, i.e. the corresponding elements generate the unit ideal. -/
lemma factorizationTargetCover_span {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, w} A B) :
    Ideal.span (factorizationTargetCover F) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨M, hM, hspan⟩ := Ideal.ne_top_iff_exists_maximal.mp hne
  let q : PrimeSpectrum B := ⟨M, hM.isPrime⟩
  let p := PrimeSpectrum.comap (algebraMap F.middle B) q
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hp, hg⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show p ∈ Set.range (PrimeSpectrum.comap (algebraMap F.middle B)) from ⟨q, rfl⟩)
      F.isOpenEmbedding_comap.isOpen_range
  have hnot : algebraMap F.middle B g ∉ q.asIdeal := by
    simpa [p, PrimeSpectrum.comap_asIdeal] using hp
  exact hnot (hspan (Ideal.subset_span ⟨g, hg, rfl⟩))

/-- On a distinguished open coming from the intermediate algebra, the target is an away
localization of the intermediate algebra. -/
private lemma nonempty_away_algEquiv {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, w} A B) (g : F.middle)
    (hg : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum F.middle)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap F.middle B))) :
    Nonempty (Localization.Away g ≃ₐ[F.middle] Localization.Away (algebraMap F.middle B g)) :=
  ⟨AlgEquiv.ofBijective (Localization.awayMapₐ (Algebra.ofId F.middle B) g)
    (F.awayMap_bijective g hg)⟩

/-- The target of a finite-open factorization is of finite type over the intermediate
algebra. -/
lemma finiteType_of_finiteOpenFactorization {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, w} A B) :
    Algebra.FiniteType F.middle B := by
  classical
  apply Algebra.FiniteType.of_span_eq_top_target (factorizationTargetCover F)
    (factorizationTargetCover_span F)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨e⟩ := nonempty_away_algEquiv F g hg
  exact Algebra.FiniteType.equiv inferInstance e

/-- An algebra is quasi-finite as soon as it is quasi-finite after inverting each element of a
set generating the unit ideal. -/
lemma quasiFinite_of_span_eq_top {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (s : Set S) (hs : Ideal.span s = ⊤)
    (H : ∀ r ∈ s, Algebra.QuasiFinite R (Localization.Away r)) :
    Algebra.QuasiFinite R S := by
  obtain ⟨t, ht, htspan⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  let s₀ : Set S := t
  rw [Algebra.quasiFinite_iff]
  intro P hP
  have hfin (r : s₀) :
      Module.Finite P.ResidueField (P.Fiber (Localization.Away r.1)) := by
    have hq : Algebra.QuasiFinite R (Localization.Away r.1) := H r.1 (ht r.2)
    infer_instance
  let φ (r : s₀) : P.Fiber S →ₐ[P.ResidueField]
      P.Fiber (Localization.Away r.1) :=
    Algebra.TensorProduct.map (.id _ _) (IsScalarTower.toAlgHom _ _ _)
  let f : P.Fiber S →ₐ[P.ResidueField]
      Π r : s₀, P.Fiber (Localization.Away r.1) := AlgHom.pi φ
  have : Module.Finite P.ResidueField
      (Π r : s₀, P.Fiber (Localization.Away r.1)) := Module.Finite.pi
  have : IsNoetherian P.ResidueField
      (Π r : s₀, P.Fiber (Localization.Away r.1)) :=
    isNoetherian_of_isNoetherianRing_of_finite ..
  suffices Function.Injective f from .of_injective f.toLinearMap this
  rw [injective_iff_map_eq_zero]
  intro a ha
  apply eq_zero_of_localization _ fun J hJ => ?_
  let I := (PrimeSpectrum.primesOverOrderIsoFiber R S P).symm ⟨J, inferInstance⟩
  have hnot : ¬ s₀ ⊆ I.1 := fun h =>
    Ideal.IsPrime.ne_top' (top_le_iff.mp (htspan.symm.trans_le (Ideal.span_le.mpr h)))
  obtain ⟨r, hrs, hrI⟩ := Set.not_subset.mp hnot
  have hrJ : Algebra.TensorProduct.includeRight r ∉ J := by
    simpa [Submonoid.powers_le] using! hrI
  let fS : S →+* Localization.AtPrime J :=
    (algebraMap (P.Fiber S) (Localization.AtPrime J)).comp
      Algebra.TensorProduct.includeRight.toRingHom
  let : Algebra S (Localization.AtPrime J) := fS.toAlgebra
  let : IsScalarTower R S (Localization.AtPrime J) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext x
      rw [IsScalarTower.algebraMap_apply R (P.Fiber S) (Localization.AtPrime J)]
      change (algebraMap (P.Fiber S) (Localization.AtPrime J))
          (algebraMap R (P.Fiber S) x) =
        (algebraMap (P.Fiber S) (Localization.AtPrime J))
          (Algebra.TensorProduct.includeRight (algebraMap R S x))
      rw [Algebra.TensorProduct.algebraMap_apply']
      rfl)
  have hunit : IsUnit ((IsScalarTower.toAlgHom R S (Localization.AtPrime J)) r) := by
    change IsUnit (algebraMap (P.Fiber S) (Localization.AtPrime J)
      (Algebra.TensorProduct.includeRight r))
    exact IsLocalization.map_units (M := J.primeCompl) (Localization.AtPrime J)
      ⟨Algebra.TensorProduct.includeRight r, hrJ⟩
  let g : Localization.Away r →ₐ[R] Localization.AtPrime J :=
    IsLocalization.Away.liftAlgHom r (f := IsScalarTower.toAlgHom R S
      (Localization.AtPrime J)) hunit
  let ψ : P.Fiber (Localization.Away r) →ₐ[P.ResidueField] Localization.AtPrime J :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) g (fun _ _ => .all _ _)
  have hgcomp : g.comp (IsScalarTower.toAlgHom R S (Localization.Away r)) =
      IsScalarTower.toAlgHom R S (Localization.AtPrime J) := by
    ext b
    simp [g, IsLocalization.Away.liftAlgHom]
  have hψ : ψ.comp (φ ⟨r, hrs⟩) = IsScalarTower.toAlgHom _ _ _ := by
    ext a
    calc
      ((ψ.comp (φ ⟨r, hrs⟩)).restrictScalars R).comp
          Algebra.TensorProduct.includeRight a =
        g (algebraMap S (Localization.Away r) a) := by
          simp [φ, ψ]
      _ = (IsScalarTower.toAlgHom R S (Localization.AtPrime J)) a :=
        congrArg (fun k : S →ₐ[R] Localization.AtPrime J => k a) hgcomp
      _ = ((IsScalarTower.toAlgHom P.ResidueField (P.Fiber S)
          (Localization.AtPrime J)).restrictScalars R).comp
          Algebra.TensorProduct.includeRight a := by
        change fS a = _
        rfl
  exact (congrArg (fun g => g a) hψ).symm.trans
    (show ψ (f a ⟨r, hrs⟩) = 0 by simp only [ha, Pi.zero_apply, map_zero])

/-- The target of a finite-open factorization is quasi-finite over the intermediate
algebra. -/
lemma quasiFinite_of_finiteOpenFactorization {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, w} A B) :
    Algebra.QuasiFinite F.middle B := by
  classical
  apply quasiFinite_of_span_eq_top (factorizationTargetCover F)
    (factorizationTargetCover_span F)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨e⟩ := nonempty_away_algEquiv F g hg
  exact (Algebra.QuasiFinite.iff_of_algEquiv e).mp
    (Algebra.QuasiFinite.of_isLocalization (Submonoid.powers g))

end dualizingModule

end DCAG.Discriminant
