/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/SmoothGenericFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.Reduced
public import SchemeTheory.MoreOnMorphisms.FibrewiseDense
public import SchemeTheory.MoreOnMorphisms.IrreducibleLocus
public import SchemeTheory.MoreOnMorphisms.SpreadOut
public import SchemeTheory.Varieties.GeometricallyReduced.SmoothLocus

/-!
# Constructibility of the geometrically reduced fibre locus

Let $C$ be an algebra of finite type over a Noetherian ring $A$. The set of points of
$\mathrm{Spec}\, A$ with geometrically reduced fibre is constructible. If $A$ is a domain and the
generic fibre is geometrically reduced, the set contains a nonempty open subset.

## Main results

* `Algebra.dense_smoothLocus_of_isGeometricallyReduced`: the smooth locus of a geometrically reduced
  algebra over a field is dense
* `Algebra.exists_smooth_away_dense_genericFibre`: if the generic fibre is geometrically reduced,
  then finitely many basic opens smooth over the base are schematically dense in it
* `Algebra.exists_basicOpen_subset_geometricallyReducedFibreLocus`: the open subset of the base
* `Algebra.isConstructible_geometricallyReducedFibreLocus_of_finiteType`: constructibility

## References

* [Stacks Project, Tag 0578](https://stacks.math.columbia.edu/tag/0578)
* [Stacks Project, Tag 0579](https://stacks.math.columbia.edu/tag/0579)
* [Stacks Project, Tag 056V](https://stacks.math.columbia.edu/tag/056V)
-/

@[expose] public section

open PrimeSpectrum Topology

open scoped TensorProduct

universe u

namespace Algebra

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The smooth locus of a geometrically reduced algebra over a field is dense. -/
theorem dense_smoothLocus_of_isGeometricallyReduced (k A : Type u) [Field k] [CommRing A]
    [Algebra k A] [IsGeometricallyReduced k A] : Dense (smoothLocus k A) := by
  intro p
  obtain ⟨q, hqmin, hqle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := p.asIdeal)
    bot_le
  have hqprime : q.IsPrime := hqmin.1.1
  refine closure_mono (Set.singleton_subset_iff.mpr
    (mem_smoothLocus_of_mem_minimalPrimes k A ⟨q, hqprime⟩ hqmin)) ?_
  exact (PrimeSpectrum.le_iff_mem_closure (⟨q, hqprime⟩ : PrimeSpectrum A) p).mp hqle

/-- The smooth locus of an algebra of finite presentation is the union of the basic opens of the
elements with smooth localization. -/
theorem smoothLocus_eq_iUnion_basicOpen (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [FinitePresentation R A] :
    smoothLocus R A =
      ⋃ g : {g : A // Smooth R (Localization.Away g)},
        (basicOpen (g : A) : Set (PrimeSpectrum A)) :=
  Set.Subset.antisymm
    (fun p hp => by
      have : IsSmoothAt R p.asIdeal := hp
      obtain ⟨g, hgp, hg⟩ := IsSmoothAt.exists_notMem_smooth R p.asIdeal
      exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, (mem_basicOpen g p).mpr hgp⟩)
    (Set.iUnion_subset fun g =>
      basicOpen_subset_smoothLocus_iff_smooth.mpr g.2)

/-- In a reduced ring, an element annihilated by all members of a family is zero if the basic opens
of the family cover a dense subset of the spectrum. -/
theorem eq_zero_of_forall_mul_eq_zero_of_dense {A : Type u} [CommRing A] [IsReduced A]
    {ι : Type*} (g : ι → A)
    (hd : Dense (⋃ i, (basicOpen (g i) : Set (PrimeSpectrum A)))) (z : A)
    (hz : ∀ i, g i * z = 0) : z = 0 := by
  by_contra hz0
  have hne : (basicOpen z : Set (PrimeSpectrum A)).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun h => hz0 ?_
    exact IsReduced.eq_zero z (basicOpen_eq_bot_iff z |>.mp (TopologicalSpace.Opens.ext h))
  obtain ⟨p, hpz, hpU⟩ := hd.inter_open_nonempty _ (basicOpen z).isOpen hne
  obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hpU
  rw [SetLike.mem_coe, mem_basicOpen] at hpz hpi
  rcases p.isPrime.mem_or_mem (hz i ▸ p.asIdeal.zero_mem) with h | h
  · exact hpi h
  · exact hpz h

/-- If the generic point of `Spec D`, for a domain `D`, is in the geometrically reduced fibre locus
of `T`, then the base change of `T` to the fraction field of `D` is geometrically reduced. -/
theorem isGeometricallyReduced_fractionRing_tensorProduct {D T : Type u} [CommRing D]
    [IsDomain D] [CommRing T] [Algebra D T]
    (hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈ geometricallyReducedFibreLocus D T) :
    IsGeometricallyReduced (FractionRing D) (FractionRing D ⊗[D] T) := by
  rw [isGeometricallyReduced_field_iff]
  have hinj : Function.Injective (algebraMap D (AlgebraicClosure (FractionRing D))) := by
    rw [IsScalarTower.algebraMap_eq D (FractionRing D) (AlgebraicClosure (FractionRing D))]
    exact (algebraMap (FractionRing D) (AlgebraicClosure (FractionRing D))).injective.comp
      (IsFractionRing.injective D (FractionRing D))
  exact (isReduced_congr
    (fibreTensorEquiv D T (FractionRing D) (AlgebraicClosure (FractionRing D)))).mp
      (hgen _ ((RingHom.injective_iff_ker_eq_bot _).mp hinj))

/-- The smooth locus of the generic fibre of an algebra `T` of finite presentation over a ring `D`
is the union of the basic opens of the elements of `T` with smooth localization over `D`. -/
private theorem smoothLocus_fractionRing_tensorProduct (D T : Type u) [CommRing D]
    [CommRing T] [Algebra D T] [FinitePresentation D T] :
    smoothLocus (FractionRing D) (FractionRing D ⊗[D] T) =
      ⋃ g : {g : T // Smooth D (Localization.Away g)},
        (basicOpen ((1 : FractionRing D) ⊗ₜ[D] (g : T)) :
          Set (PrimeSpectrum (FractionRing D ⊗[D] T))) := by
  rw [← smoothLocus_comap_of_isPushout D T (FractionRing D) (FractionRing D ⊗[D] T),
    smoothLocus_eq_iUnion_basicOpen D T, Set.preimage_iUnion]
  rfl

/-- Let `T` be an algebra of finite type over a Noetherian domain `D` with geometrically reduced
generic fibre. There are finitely many elements `g j` of `T` such that `T` is smooth over `D` away
from each `g j`, and an element of the generic fibre annihilated by all `g j` is zero. -/
theorem exists_smooth_away_dense_genericFibre (D T : Type u) [CommRing D] [IsDomain D]
    [IsNoetherianRing D] [CommRing T] [Algebra D T] [FiniteType D T]
    (hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈ geometricallyReducedFibreLocus D T) :
    ∃ (m : ℕ) (g : Fin m → T), (∀ j, Smooth D (Localization.Away (g j))) ∧
      ∀ z : FractionRing D ⊗[D] T,
        (∀ j, ((1 : FractionRing D) ⊗ₜ g j) * z = 0) → z = 0 := by
  classical
  have : FinitePresentation D T := FinitePresentation.of_finiteType.mp inferInstance
  have hgr : IsGeometricallyReduced (FractionRing D) (FractionRing D ⊗[D] T) :=
    isGeometricallyReduced_fractionRing_tensorProduct hgen
  have : IsNoetherianRing (FractionRing D ⊗[D] T) :=
    FiniteType.isNoetherianRing (FractionRing D) (FractionRing D ⊗[D] T)
  have : IsReduced (FractionRing D ⊗[D] T) := isReduced_of_isGeometricallyReduced (FractionRing D)
  obtain ⟨t, ht⟩ := (TopologicalSpace.NoetherianSpace.isCompact _).elim_finite_subcover _
    (fun _ => (basicOpen _).isOpen) (smoothLocus_fractionRing_tensorProduct D T).subset
  refine ⟨t.card, fun j => (t.equivFin.symm j).1.1, fun j => (t.equivFin.symm j).1.2,
    fun z hz => ?_⟩
  refine eq_zero_of_forall_mul_eq_zero_of_dense _
    ((dense_smoothLocus_of_isGeometricallyReduced (FractionRing D)
      (FractionRing D ⊗[D] T)).mono fun p hp => ?_) z hz
  obtain ⟨i, hit, hpi⟩ := Set.mem_iUnion₂.mp (ht hp)
  exact Set.mem_iUnion.mpr ⟨t.equivFin ⟨i, hit⟩, by simpa using hpi⟩

/-- If `T` is smooth over `D` away from `g`, then the localization of `K ⊗[D] T` at `1 ⊗ g` is
reduced for every field `K` over `D`. -/
theorem isReduced_localizationAway_one_tmul_of_smooth {D T : Type u} [CommRing D] [CommRing T]
    [Algebra D T] (g : T) [Smooth D (Localization.Away g)] (K : Type u) [Field K] [Algebra D K] :
    IsReduced (Localization.Away ((1 : K) ⊗ₜ[D] g : K ⊗[D] T)) :=
  (isReduced_congr (IsLocalization.Away.tensorProductEquivTMulRight D K g
    (Localization.Away g)).toRingEquiv).mp
      (isReduced_of_smooth K (K ⊗[D] Localization.Away g))

/-- Let `T` be an algebra of finite type over a Noetherian domain `D` with geometrically reduced
generic fibre. The geometrically reduced fibre locus contains a nonempty basic open of `Spec D`. -/
theorem exists_basicOpen_subset_geometricallyReducedFibreLocus (D T : Type u) [CommRing D]
    [IsDomain D] [IsNoetherianRing D] [CommRing T] [Algebra D T] [FiniteType D T]
    (hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈ geometricallyReducedFibreLocus D T) :
    ∃ f : D, f ≠ 0 ∧ (basicOpen f : Set (PrimeSpectrum D)) ⊆
      geometricallyReducedFibreLocus D T := by
  obtain ⟨m, g, hsmooth, hdense⟩ := exists_smooth_away_dense_genericFibre D T hgen
  exact exists_basicOpen_subset_geometricallyReducedFibreLocus_of_forall_isReduced_away g hdense
    fun K _ _ j => have := hsmooth j; isReduced_localizationAway_one_tmul_of_smooth (g j) K

/-- The geometrically reduced fibre locus of an algebra of finite type over a Noetherian ring is
constructible [Stacks 0579]. -/
theorem isConstructible_geometricallyReducedFibreLocus_of_finiteType (A C : Type u) [CommRing A]
    [IsNoetherianRing A] [CommRing C] [Algebra A C] [FiniteType A C] :
    IsConstructible (geometricallyReducedFibreLocus A C) :=
  isConstructible_geometricallyReducedFibreLocus_of_goodGeneric
    (fun D T _ _ _ _ _ _ => exists_basicOpen_subset_geometricallyReducedFibreLocus D T) A C

end Algebra

end
