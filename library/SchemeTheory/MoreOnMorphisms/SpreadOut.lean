/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIntegral/SpreadOut.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Generic fibres that are not geometrically reduced

Let `D` be a Noetherian domain and `T` a `D`-algebra of finite type.

## Main definitions

* `Algebra.subalgebraTensorMap`: the map `E ⊗[D] T → K ⊗[D] T` for a subalgebra `E` of `K`.

## Main results

* `Algebra.exists_ne_zero_disjoint_geometricallyReducedFibreLocus`: if the generic fibre of `T` is
  not geometrically reduced, then neither are the fibres over a nonempty basic open of `Spec D`.
* `Algebra.exists_subalgebra_finiteType_free`: a finite subset of a field `K` containing `D` lies in
  a subalgebra `E` of finite type such that `E ⊗[D] T` is free over `E`.
* `PrimeSpectrum.exists_ne_zero_basicOpen_subset_of_isConstructible`: a constructible subset of the
  spectrum of a domain that contains the generic point contains a nonempty basic open.
* `Algebra.isConstructible_geometricallyReducedFibreLocus_of_goodGeneric`: the geometrically reduced
  fibre locus is constructible if, over each Noetherian domain with geometrically reduced generic
  fibre, it contains a nonempty basic open.

## References

* [Stacks Project, Tag 0577](https://stacks.math.columbia.edu/tag/0577)
* [Stacks Project, Tag 0579](https://stacks.math.columbia.edu/tag/0579)
* [Stacks Project, Tag 051Z](https://stacks.math.columbia.edu/tag/051Z)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat PrimeSpectrum Topology

open scoped TensorProduct

universe u

namespace PrimeSpectrum

/-- Let `E` be a constructible subset of the spectrum of a domain that contains the generic point.
Then `D(f) ⊆ E` for some `f ≠ 0`. -/
theorem exists_ne_zero_basicOpen_subset_of_isConstructible {R : Type u} [CommRing R] [IsDomain R]
    {E : Set (PrimeSpectrum R)} (hE : IsConstructible E)
    (hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ E) :
    ∃ f : R, f ≠ 0 ∧ (basicOpen f : Set (PrimeSpectrum R)) ⊆ E := by
  obtain ⟨C, hC⟩ := exists_constructibleSetData_iff.mpr hE
  subst hC
  obtain ⟨c, hcC, hc1, hc2⟩ := Set.mem_iUnion₂.mp hbot
  refine ⟨c.f, fun h0 ↦ hc2 (by simp [h0]), fun p hp ↦ Set.mem_biUnion hcC ⟨?_, ?_⟩⟩
  · rw [mem_zeroLocus] at hc1 ⊢
    intro x hx
    have hx0 := hc1 hx
    simp only [SetLike.mem_coe, Ideal.mem_bot] at hx0
    exact hx0 ▸ p.asIdeal.zero_mem
  · simpa [mem_zeroLocus] using (mem_basicOpen _ _).mp hp

end PrimeSpectrum

namespace Algebra

section Subalgebra

variable (D T K : Type u) [CommRing D] [CommRing T] [Algebra D T] [CommRing K] [Algebra D K]

/-- The map `E ⊗[D] T → K ⊗[D] T` for a subalgebra `E` of `K`. -/
noncomputable def subalgebraTensorMap (E : Subalgebra D K) : ↥E ⊗[D] T →ₐ[D] K ⊗[D] T :=
  TensorProduct.map E.val (AlgHom.id D T)

/-- The map `E ⊗[D] T → K ⊗[D] T` maps `e ⊗ t` to `e ⊗ t`. -/
@[simp]
theorem subalgebraTensorMap_tmul (E : Subalgebra D K) (e : ↥E) (t : T) :
    subalgebraTensorMap D T K E (e ⊗ₜ t) = (e : K) ⊗ₜ t := rfl

/-- Let `E` be a subalgebra of `K`.  If `D → K` is injective, then so is `D → E`. -/
theorem injective_algebraMap_subalgebra (hDK : Function.Injective (algebraMap D K))
    (E : Subalgebra D K) : Function.Injective (algebraMap D ↥E) := fun x y hxy ↦ by
  refine hDK ?_
  rw [IsScalarTower.algebraMap_apply D ↥E K, IsScalarTower.algebraMap_apply D ↥E K, hxy]

/-- Let `x = ∑ aᵢ ⊗ tᵢ` in `K ⊗[D] T` with all `aᵢ` in a subalgebra `E`.  Then `x` is in the image
of `E ⊗[D] T`. -/
theorem mem_range_subalgebraTensorMap {E : Subalgebra D K} {x : K ⊗[D] T}
    {s : Finset (K × T)} (hmem : ∀ i ∈ s, i.1 ∈ E) (hx : x = ∑ i ∈ s, i.1 ⊗ₜ i.2) :
    x ∈ Set.range (subalgebraTensorMap D T K E) := by
  have hrange : x ∈ LinearMap.range (subalgebraTensorMap D T K E).toLinearMap := by
    rw [hx]
    refine Submodule.sum_mem _ fun i hi ↦ ⟨(⟨i.1, hmem i hi⟩ : ↥E) ⊗ₜ i.2, ?_⟩
    simp
  obtain ⟨z, hz⟩ := hrange
  exact ⟨z, hz⟩

/-- Let `E` be a subalgebra of a field `K` such that `E ⊗[D] T` is free over `E`.  Then `E ⊗[D] T →
K ⊗[D] T` is injective. -/
theorem subalgebraTensorMap_injective {K : Type u} [Field K] [Algebra D K] (E : Subalgebra D K)
    [Module.Free ↥E (↥E ⊗[D] T)] : Function.Injective (subalgebraTensorMap D T K E) := by
  have hkey : ∀ z : ↥E ⊗[D] T,
      TensorProduct.cancelBaseChange D ↥E ↥E K T ((1 : K) ⊗ₜ[↥E] z) =
        subalgebraTensorMap D T K E z := by
    intro z
    induction z with
    | tmul e t => simp [Algebra.smul_def]
    | add z w hz hw => rw [TensorProduct.tmul_add, map_add, hz, hw, map_add]
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hz0
  refine Module.Free.one_tmul_ne_zero ↥E K Subtype.val_injective hz0 ?_
  have hzz := hkey z
  rw [hz] at hzz
  exact (map_eq_zero_iff _ (AlgEquiv.injective _)).mp hzz

end Subalgebra

variable {D T : Type u} [CommRing D] [IsDomain D] [IsNoetherianRing D] [CommRing T] [Algebra D T]

omit [IsNoetherianRing D] in
/-- Let `D` be a domain, `T` a `D`-algebra of finite type, and `K` a field with `D → K` injective.
Then each finite subset of `K` lies in a subalgebra `E` of finite type over `D` such that `E ⊗[D] T`
is free over `E`. -/
theorem exists_subalgebra_finiteType_free [Algebra.FiniteType D T] (K : Type u) [Field K]
    [Algebra D K] (hDK : Function.Injective (algebraMap D K)) (c : Finset K) :
    ∃ (E : Subalgebra D K) (_ : Algebra.FiniteType D ↥E) (_ : Module.Free ↥E (↥E ⊗[D] T)),
      ∀ x ∈ c, x ∈ E := by
  obtain ⟨g, hg0, hgfree⟩ := Module.Free.exists_ne_zero_of_isReduced D T
  have hgK : algebraMap D K g ≠ 0 := fun h0 ↦ hg0 (hDK (by rw [h0, map_zero]))
  set E : Subalgebra D K := Algebra.adjoin D (↑c ∪ {(algebraMap D K g)⁻¹}) with hE
  have hginv : (algebraMap D K g)⁻¹ ∈ E := Algebra.subset_adjoin (Set.mem_union_right _ rfl)
  have hft : Algebra.FiniteType D ↥E :=
    Algebra.FiniteType.adjoin_of_finite (c.finite_toSet.union (Set.finite_singleton _))
  have hunit : IsUnit (algebraMap D ↥E g) := by
    refine IsUnit.of_mul_eq_one ⟨(algebraMap D K g)⁻¹, hginv⟩ (Subtype.ext ?_)
    rw [Subalgebra.coe_mul, Subalgebra.coe_one,
      show ((algebraMap D ↥E g : ↥E) : K) = algebraMap D K g from rfl]
    exact mul_inv_cancel₀ hgK
  let : Algebra (Localization.Away g) ↥E := (IsLocalization.Away.lift g hunit).toAlgebra
  have : IsScalarTower D (Localization.Away g) ↥E :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.lift_comp _).symm
  exact ⟨E, hft, Module.Free.of_equiv
    (TensorProduct.cancelBaseChange D (Localization.Away g) ↥E ↥E T).toLinearEquiv,
    fun _ hx ↦ Algebra.subset_adjoin (Set.mem_union_left _ hx)⟩

/-- Let `D ⊆ E` be domains with `D` Noetherian and `E` of finite type over `D`, and let `h ≠ 0` in
`E`.  If the primes in `D(h)` lie over primes that are not in a subset `Z` of `Spec D`, then `Z` is
disjoint from a nonempty basic open of `Spec D`. -/
@[ega "IV 10.5.1" "c) ⇒ d)"]
theorem exists_ne_zero_disjoint_of_forall_not_mem_comap (E : Type u) [CommRing E] [IsDomain E]
    [Algebra D E] [Algebra.FiniteType D E] (hDE : Function.Injective (algebraMap D E))
    {Z : Set (PrimeSpectrum D)} {h : E} (hh0 : h ≠ 0)
    (hh : ∀ q : PrimeSpectrum E, h ∉ q.asIdeal → comap (algebraMap D E) q ∉ Z) :
    ∃ f : D, f ≠ 0 ∧ Disjoint (basicOpen f : Set (PrimeSpectrum D)) Z := by
  have hfp : (algebraMap D E).FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp ‹_›)
  have hcon : IsConstructible (comap (algebraMap D E) '' (basicOpen h : Set (PrimeSpectrum E))) :=
    isConstructible_comap_image hfp isConstructible_basicOpen
  have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈
      comap (algebraMap D E) '' (basicOpen h : Set (PrimeSpectrum E)) := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa using hh0, PrimeSpectrum.ext ?_⟩
    rw [comap_asIdeal, ← RingHom.ker_eq_comap_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).mp hDE
  obtain ⟨f, hf0, hfsub⟩ := exists_ne_zero_basicOpen_subset_of_isConstructible hcon hbot
  refine ⟨f, hf0, Set.disjoint_left.mpr fun p hp hpl ↦ ?_⟩
  obtain ⟨q, hq, rfl⟩ := hfsub hp
  exact hh q (by simpa using hq) hpl

/-- Let `D → K` be injective for a field `K`, and `Z` a subset of `Spec D`.  Suppose that for each
subalgebra `E` of `K` that contains a given finite set and for which `E ⊗[D] T` is free over `E`,
the primes in a nonempty basic open of `Spec E` lie over primes outside `Z`.  Then `Z` is disjoint
from a nonempty basic open of `Spec D`. -/
private theorem exists_ne_zero_disjoint_of_forall_free_subalgebra [Algebra.FiniteType D T]
    (K : Type u) [Field K] [Algebra D K] (hDK : Function.Injective (algebraMap D K))
    (c : Finset K) {Z : Set (PrimeSpectrum D)}
    (H : ∀ E : Subalgebra D K, Module.Free ↥E (↥E ⊗[D] T) → (∀ x ∈ c, x ∈ E) →
      Function.Injective (subalgebraTensorMap D T K E) →
      ∃ h : ↥E, h ≠ 0 ∧ ∀ q : PrimeSpectrum ↥E, h ∉ q.asIdeal →
        comap (algebraMap D ↥E) q ∉ Z) :
    ∃ f : D, f ≠ 0 ∧ Disjoint (basicOpen f : Set (PrimeSpectrum D)) Z := by
  obtain ⟨E, hft, hfree, hcE⟩ := exists_subalgebra_finiteType_free (T := T) K hDK c
  obtain ⟨h, hh0, hh⟩ := H E hfree hcE (subalgebraTensorMap_injective D T E)
  exact exists_ne_zero_disjoint_of_forall_not_mem_comap ↥E
    (injective_algebraMap_subalgebra D K hDK E) hh0 hh

/-- Let `K` be a field with `D → K` injective such that `T ⊗[D] K` is not reduced.  Then the
geometrically reduced fibre locus of `T` is disjoint from a nonempty basic open of `Spec D`. -/
theorem exists_ne_zero_disjoint_geometricallyReducedFibreLocus_of_not_isReduced
    [Algebra.FiniteType D T] (K : Type u) [Field K] [Algebra D K]
    (hDK : Function.Injective (algebraMap D K)) (hK : ¬ IsReduced (T ⊗[D] K)) :
    ∃ f : D, f ≠ 0 ∧ Disjoint (basicOpen f : Set (PrimeSpectrum D))
      (geometricallyReducedFibreLocus D T) := by
  classical
  have hK' : ¬ IsReduced (K ⊗[D] T) := fun hred ↦
    hK ((isReduced_congr (TensorProduct.comm D T K).toRingEquiv).mpr hred)
  obtain ⟨x, hnil, hx⟩ : ∃ x : K ⊗[D] T, IsNilpotent x ∧ x ≠ 0 := by
    by_contra hc
    exact hK' ⟨fun x hxnil ↦ by by_contra hx0; exact hc ⟨x, hxnil, hx0⟩⟩
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset x
  refine exists_ne_zero_disjoint_of_forall_free_subalgebra (T := T) K hDK (s.image Prod.fst)
    fun E _ hcE hinj ↦ ?_
  obtain ⟨a, ha⟩ := mem_range_subalgebraTensorMap D T K
    (fun i hi ↦ hcE _ (Finset.mem_image_of_mem _ hi)) hs
  obtain ⟨n, hn⟩ := hnil
  exact exists_ne_zero_forall_not_mem_geometricallyReducedFibreLocus_of_free ↥E
    (a := a) (fun h0 ↦ hx (by rw [← ha, h0, map_zero]))
    ⟨n, hinj (by rw [map_pow, ha, hn, map_zero])⟩

/-- If the generic point of `Spec D` is not in the geometrically reduced fibre locus of `T`, then
the locus is disjoint from a nonempty basic open of `Spec D`. -/
theorem exists_ne_zero_disjoint_geometricallyReducedFibreLocus [Algebra.FiniteType D T]
    (hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∉ geometricallyReducedFibreLocus D T) :
    ∃ f : D, f ≠ 0 ∧ Disjoint (basicOpen f : Set (PrimeSpectrum D))
      (geometricallyReducedFibreLocus D T) := by
  obtain ⟨K, hfield, halg, hker, hnd⟩ := (not_mem_geometricallyReducedFibreLocus_iff _).mp hgen
  exact exists_ne_zero_disjoint_geometricallyReducedFibreLocus_of_not_isReduced K
    ((RingHom.injective_iff_ker_eq_bot _).mpr hker) hnd

/-- Let `Z` be a subset of the spectrum of a domain.  Suppose that `Z` contains a nonempty basic
open if it contains the generic point, and is disjoint from one if it does not.  Then one of the two
holds. -/
private theorem exists_ne_zero_subset_or_disjoint {A : Type u} [CommRing A] [IsDomain A]
    {Z : Set (PrimeSpectrum A)}
    (hgood : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ Z →
      ∃ f : A, f ≠ 0 ∧ (basicOpen f : Set (PrimeSpectrum A)) ⊆ Z)
    (hbad : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∉ Z →
      ∃ f : A, f ≠ 0 ∧ Disjoint (basicOpen f : Set (PrimeSpectrum A)) Z) :
    ∃ f : A, f ≠ 0 ∧
      ((basicOpen f : Set (PrimeSpectrum A)) ⊆ Z ∨
        Disjoint (basicOpen f : Set (PrimeSpectrum A)) Z) := by
  by_cases hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ Z
  · obtain ⟨f, hf0, hf⟩ := hgood hgen
    exact ⟨f, hf0, Or.inl hf⟩
  · obtain ⟨f, hf0, hf⟩ := hbad hgen
    exact ⟨f, hf0, Or.inr hf⟩

/-- Suppose that for each Noetherian domain `D` and `D`-algebra `T` of finite type with
geometrically reduced generic fibre, the geometrically reduced fibre locus contains a nonempty basic
open.  Then the locus is constructible for each algebra of finite type over a Noetherian ring. -/
theorem isConstructible_geometricallyReducedFibreLocus_of_goodGeneric
    (hgood : ∀ (D T : Type u) [CommRing D] [IsDomain D] [IsNoetherianRing D] [CommRing T]
      [Algebra D T] [Algebra.FiniteType D T],
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum D) ∈ geometricallyReducedFibreLocus D T →
        ∃ f : D, f ≠ 0 ∧ (basicOpen f : Set (PrimeSpectrum D)) ⊆
          geometricallyReducedFibreLocus D T)
    (A C : Type u) [CommRing A] [IsNoetherianRing A] [CommRing C] [Algebra A C]
    [Algebra.FiniteType A C] :
    IsConstructible (geometricallyReducedFibreLocus A C) :=
  isConstructible_fibreLocus (fun _ _ _ _ e ↦ isReduced_congr e)
    (fun D T _ _ _ _ _ _ ↦ exists_ne_zero_subset_or_disjoint (hgood D T)
      exists_ne_zero_disjoint_geometricallyReducedFibreLocus) A C

end Algebra
