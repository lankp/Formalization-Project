/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/FactorizationRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Logic.Equiv.PartialEquiv
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModule

/-!
# The finite-open factorization of a localization of the target

Let `A → B' → B` be a finite-open factorization and `g ∈ B`. Then `A → B' → B_g` is one as well.

## Main definitions

* `DCAG.Discriminant.locFact`: the finite-open factorization of an away localization `Bg` of the
  target induced by one of the target itself.

## Main results

* `DCAG.Discriminant.unit_image_of_range_localization`: if the basic open of an element `c` of the
  intermediate algebra lies inside the image of the spectrum of an away localization `Bg` of the
  target, then the localizing element `g` becomes a unit in the away localization of the target at
  `c`.
* `DCAG.Discriminant.awayMap_bijective_if_unit`: inverting an element `c` of a ring is unaffected by
  first inverting an element `g` that is already a unit after inverting `c`: the induced map of away
  localizations is bijective.

## References

* [Stacks Project, Tag 0BT2](https://stacks.math.columbia.edu/tag/0BT2)
-/

@[expose] public section

namespace DCAG.Discriminant

universe u v w x y

open Topology

/-- If the basic open of an element `c` of the intermediate algebra lies inside the image of the
spectrum of an away localization `Bg` of the target, then the localizing element `g` becomes a unit
in the away localization of the target at `c`. -/
lemma unit_image_of_range_localization
    {A : Type u} {B : Type v} {Bg : Type w}
    [CommRing A] [CommRing B] [CommRing Bg]
    [Algebra A B] [Algebra B Bg] [Algebra A Bg] [IsScalarTower A B Bg]
    (g : B) [IsLocalization.Away g Bg]
    (F : FiniteOpenFactorization.{u, v, x} A B)
    [Algebra F.middle Bg] [IsScalarTower F.middle B Bg]
    (c : F.middle)
    (hc : (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum F.middle)) ⊆
        Set.range (PrimeSpectrum.comap (algebraMap F.middle Bg))) :
    IsUnit (algebraMap B (Localization.Away (algebraMap F.middle B c)) g) := by
  refine (PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit (f := algebraMap F.middle B c)
    (S := Localization.Away (algebraMap F.middle B c))).mp fun q hq ↦ ?_
  obtain ⟨q', hq'⟩ := hc (show PrimeSpectrum.comap (algebraMap F.middle B) q ∈ _ from hq)
  have h : PrimeSpectrum.comap (algebraMap B Bg) q' = q := F.isOpenEmbedding_comap.injective <| by
    rw [← hq', ← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq]
  exact h ▸ fun hg ↦ q'.2.ne_top
    (Ideal.eq_top_of_isUnit_mem _ hg (IsLocalization.Away.algebraMap_isUnit (S := Bg) g))

/-- Inverting an element `c` of a ring is unaffected by first inverting an element `g` that is
already a unit after inverting `c`: the induced map of away localizations is bijective. -/
lemma awayMap_bijective_if_unit
    {B : Type v} {Bg : Type w}
    [CommRing B] [CommRing Bg] [Algebra B Bg]
    (g c : B) [IsLocalization.Away g Bg]
    (hg : IsUnit (algebraMap B (Localization.Away c) g)) :
    Function.Bijective (Localization.awayMap (algebraMap B Bg) c) := by
  obtain ⟨n, y, hy⟩ := (IsLocalization.Away.algebraMap_isUnit_iff c).mp hg
  constructor
  · refine Localization.awayMap_injective_iff.mpr fun a ha ↦ ?_
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (S := Bg) g (ha.trans (map_zero _).symm)
    refine ⟨n * m, ?_⟩
    rw [pow_mul, hy, mul_pow, mul_right_comm, hm, mul_zero, zero_mul]
  · refine Localization.awayMap_surjective_iff.mpr fun b ↦ ?_
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj g b
    refine ⟨y ^ m * a, n * m, ?_⟩
    rw [map_mul, ← ha, pow_mul, ← map_pow _ c n, hy, map_mul, map_pow]
    ring

/-- If a ring map becomes an isomorphism after inverting `c`, and a second one after inverting the
image of `c`, then so does the composite. -/
private theorem awayMap_bijective_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (c : R) (hf : Function.Bijective (Localization.awayMap f c))
    (hg : Function.Bijective (Localization.awayMap g (f c))) :
    Function.Bijective (Localization.awayMap (g.comp f) c) := by
  constructor
  · refine Localization.awayMap_injective_iff.mpr fun a ha ↦ ?_
    obtain ⟨m, hm⟩ := Localization.awayMap_injective_iff.mp hg.1 (f a) ha
    obtain ⟨n, hn⟩ := Localization.awayMap_injective_iff.mp hf.1 (c ^ m * a) (by simpa using hm)
    exact ⟨n + m, by rw [pow_add, mul_assoc, hn]⟩
  · refine Localization.awayMap_surjective_iff.mpr fun a ↦ ?_
    obtain ⟨b, m, hb⟩ := Localization.awayMap_surjective_iff.mp hg.2 a
    obtain ⟨d, n, hd⟩ := Localization.awayMap_surjective_iff.mp hf.2 b
    exact ⟨d, n + m, by simp [hd, hb, pow_add, mul_assoc]⟩

/-- The finite-open factorization of an away localization `Bg` of the target induced by one of the
target itself. -/
noncomputable def locFact
    {A : Type u} {B : Type v} {Bg : Type w}
    [CommRing A] [CommRing B] [CommRing Bg]
    [Algebra A B] [Algebra B Bg] [Algebra A Bg] [IsScalarTower A B Bg]
    (g : B) [IsLocalization.Away g Bg]
    (F : FiniteOpenFactorization.{u, v, x} A B) :
    FiniteOpenFactorization.{u, w, x} A Bg := by
  let : Algebra F.middle Bg := Algebra.compHom Bg (algebraMap F.middle B)
  let : IsScalarTower F.middle B Bg := IsScalarTower.of_algebraMap_eq'
    (by rw [Algebra.compHom_algebraMap_eq])
  let : IsScalarTower A F.middle Bg := IsScalarTower.of_algebraMap_eq' (by
    ext a
    calc
      algebraMap A Bg a = algebraMap B Bg (algebraMap A B a) :=
        IsScalarTower.algebraMap_apply A B Bg a
      _ = algebraMap B Bg (algebraMap F.middle B (algebraMap A F.middle a)) := by
        rw [IsScalarTower.algebraMap_apply A F.middle B])
  exact {
    middle := F.middle
    commRingMiddle := F.commRingMiddle
    algebraMiddle := F.algebraMiddle
    algebraTarget := inferInstance
    scalarTower := inferInstance
    finite_middle := F.finite_middle
    isOpenEmbedding_comap := by
      rw [IsScalarTower.algebraMap_eq F.middle B Bg, PrimeSpectrum.comap_comp]
      exact F.isOpenEmbedding_comap.comp (PrimeSpectrum.localization_away_isOpenEmbedding Bg g)
    awayMap_bijective := by
      intro c hc
      have hcb : (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum F.middle)) ⊆
          Set.range (PrimeSpectrum.comap (algebraMap F.middle B)) := fun p hp ↦ by
        obtain ⟨q, rfl⟩ := hc hp
        exact ⟨PrimeSpectrum.comap (algebraMap B Bg) q, by
          rw [IsScalarTower.algebraMap_eq F.middle B Bg, PrimeSpectrum.comap_comp]; rfl⟩
      rw [IsScalarTower.algebraMap_eq F.middle B Bg]
      exact awayMap_bijective_comp _ _ c (F.awayMap_bijective c hcb)
        (awayMap_bijective_if_unit g _ (unit_image_of_range_localization g F c hc)) }

end DCAG.Discriminant
