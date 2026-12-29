/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/FactorizationRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.DiscriminantsAndDifferents.TraceElement
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.RingTheory.Flat.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.DiscriminantsAndDifferents.NoetherDifferent.Pairing
public import Preliminaries.CommutativeAlgebra.ZariskisMainTheorem

/-!
# Refining and relocating a finite-open factorization

A quasi-finite algebra admits many finite-open factorizations, and comparing constructions made
from two of them means moving between them. This file collects the four moves that are needed:
refining two factorizations to a common one, cutting a factorization down to the image of its
intermediate algebra, transporting a factorization along an isomorphism of the target, and
pushing a factorization forward along an away localization of the target.

The last of these rests on a ring-theoretic observation: if a basic open of the intermediate
algebra lands inside the image of the spectrum of an away localization of the target, then the
localizing element is already invertible on that basic open, so the away localizations of the
target and of its localization agree.

## Main definitions

* `DCAG.Discriminant.identityFactorization` is the finite-open factorization of a finite
  algebra through itself.
* `DCAG.Discriminant.locFact` is the finite-open factorization of an away localization of the
  target obtained from one of the target itself, with the same intermediate algebra.

## Main results

* `DCAG.Discriminant.unit_image_of_range_localization`: the localizing element becomes a unit
  after inverting an element of the intermediate algebra whose basic open lies in the image of
  the spectrum of the localization.
* `DCAG.Discriminant.awayMap_bijective_if_unit`: inverting an element of the target is
  unaffected by first localizing away from an element that is already invertible there.

## Implementation notes

`exists_common_finite_open_factorization` goes through the scheme-theoretic refinement of Tag
0BT0, which lives in one universe; the two intermediate algebras are therefore lifted to a
common universe first, and `DCAG.Discriminant.specMap_ulift_isOpenImmersion` converts the
ring-theoretic open-immersion data across that lift.

## References

* [Stacks Project, Tag 0BT2](https://stacks.math.columbia.edu/tag/0BT2)
-/

@[expose] public section

namespace DCAG.Discriminant

universe u v w x y

open Topology

/-- A finite algebra is its own finite-open factorization, through the identity. -/
noncomputable def identityFactorization
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] : FiniteOpenFactorization.{u, v, v} A B := by
  let : Algebra B B := Algebra.id B
  let : IsScalarTower A B B := IsScalarTower.of_algebraMap_eq' (by
    ext a
    rfl)
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ?_, ?_⟩
  · change IsOpenEmbedding (id : PrimeSpectrum B → PrimeSpectrum B)
    exact Topology.IsOpenEmbedding.id
  · intro g hg
    change Function.Bijective (Localization.awayMap (RingHom.id B) g)
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨RingHom.id _, ?_, ?_⟩ <;>
      intro x <;>
      change IsLocalization.map (M := Submonoid.powers g) (T := Submonoid.powers g)
        (Localization.Away g) (RingHom.id B) le_rfl x = x <;>
      exact IsLocalization.map_id x

/-- If the basic open of an element `c` of the intermediate algebra lies inside the image of the
spectrum of an away localization `Bg` of the target, then the localizing element `g` becomes a
unit in the away localization of the target at `c`. -/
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
  let Bc := Localization.Away (algebraMap F.middle B c)
  by_contra hnot
  obtain ⟨M, hM, hMg⟩ := exists_max_ideal_of_mem_nonunits hnot
  let q : PrimeSpectrum B := ⟨M.comap (algebraMap B Bc), hM.isPrime.comap _⟩
  let p : PrimeSpectrum F.middle := PrimeSpectrum.comap (algebraMap F.middle B) q
  have hpc : p ∈ PrimeSpectrum.basicOpen c := by
    change c ∉ p.asIdeal
    intro hcp
    have : algebraMap B Bc (algebraMap F.middle B c) ∈ M := hcp
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ this
      (IsLocalization.Away.algebraMap_isUnit _))
  obtain ⟨q', hq'⟩ := hc hpc
  let q0 : PrimeSpectrum B := PrimeSpectrum.comap (algebraMap B Bg) q'
  have hq0 : PrimeSpectrum.comap (algebraMap F.middle B) q0 = p := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap F.middle B)
      (Ideal.comap (algebraMap B Bg) q'.asIdeal) = p.asIdeal
    rw [Ideal.comap_comap]
    have htower : (algebraMap B Bg).comp (algebraMap F.middle B) =
        algebraMap F.middle Bg := by
      ext d
      exact (IsScalarTower.algebraMap_apply F.middle B Bg d).symm
    rw [htower]
    exact congrArg PrimeSpectrum.asIdeal hq'
  have hqeq : q0 = q := F.isOpenEmbedding_comap.injective hq0
  have hnotq : g ∉ q.asIdeal := by
    rw [← hqeq]
    intro hgm
    apply q'.2.ne_top
    change algebraMap B Bg g ∈ q'.asIdeal at hgm
    exact Ideal.eq_top_of_isUnit_mem _ hgm (IsLocalization.Away.algebraMap_isUnit g)
  exact hnotq hMg

/-- Inverting an element `c` of a ring is unaffected by first inverting an element `g` that is
already a unit after inverting `c`: the induced map of away localizations is bijective. -/
lemma awayMap_bijective_if_unit
    {B : Type v} {Bg : Type w}
    [CommRing B] [CommRing Bg] [Algebra B Bg]
    (g c : B) [IsLocalization.Away g Bg]
    (hg : IsUnit (algebraMap B (Localization.Away c) g)) :
    Function.Bijective (Localization.awayMap (algebraMap B Bg) c) := by
  let Bc := Localization.Away c
  let T := Localization.Away (algebraMap B Bg c)
  let φ := Localization.awayMap (algebraMap B Bg) c
  let ψ₁ : Bg →+* Bc := IsLocalization.Away.lift g (g := algebraMap B Bc) hg
  have hcunit : IsUnit (ψ₁ (algebraMap B Bg c)) := by
    rw [IsLocalization.Away.lift_eq g hg]
    exact IsLocalization.Away.algebraMap_isUnit c
  let ψ : T →+* Bc := IsLocalization.Away.lift (algebraMap B Bg c) (g := ψ₁) hcunit
  have hy : Submonoid.powers c ≤
      Submonoid.comap (algebraMap B Bg) (Submonoid.powers (algebraMap B Bg c)) := by
    intro t ht
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff t c).mp ht
    exact ⟨n, by simp⟩
  have hmap : φ.comp (algebraMap B Bc) =
      (algebraMap Bg T).comp (algebraMap B Bg) := by
    change (IsLocalization.map T (algebraMap B Bg) hy).comp (algebraMap B Bc) = _
    exact IsLocalization.map_comp hy
  have hBg : φ.comp ψ₁ = algebraMap Bg T := by
    apply IsLocalization.ringHom_ext (.powers g)
    calc
      (φ.comp ψ₁).comp (algebraMap B Bg) =
          φ.comp (ψ₁.comp (algebraMap B Bg)) := by rw [RingHom.comp_assoc]
      _ = φ.comp (algebraMap B Bc) := by rw [IsLocalization.Away.lift_comp]
      _ = (algebraMap Bg T).comp (algebraMap B Bg) := hmap
  have hleft : ψ.comp φ = RingHom.id Bc := by
    apply IsLocalization.ringHom_ext (.powers c)
    calc
      (ψ.comp φ).comp (algebraMap B Bc) =
          ψ.comp (φ.comp (algebraMap B Bc)) := by rw [RingHom.comp_assoc]
      _ = ψ.comp ((algebraMap Bg T).comp (algebraMap B Bg)) := by rw [hmap]
      _ = (ψ.comp (algebraMap Bg T)).comp (algebraMap B Bg) := by rw [← RingHom.comp_assoc]
      _ = ψ₁.comp (algebraMap B Bg) := by rw [IsLocalization.Away.lift_comp]
      _ = algebraMap B Bc := by rw [IsLocalization.Away.lift_comp]
      _ = (RingHom.id Bc).comp (algebraMap B Bc) := by rfl
  have hright : φ.comp ψ = RingHom.id T := by
    apply IsLocalization.ringHom_ext (.powers (algebraMap B Bg c))
    calc
      (φ.comp ψ).comp (algebraMap Bg T) =
          φ.comp (ψ.comp (algebraMap Bg T)) := by rw [RingHom.comp_assoc]
      _ = φ.comp ψ₁ := by rw [IsLocalization.Away.lift_comp]
      _ = algebraMap Bg T := hBg
      _ = (RingHom.id T).comp (algebraMap Bg T) := by rfl
  constructor
  · intro a b hab
    have hla : ψ (φ a) = a := (DFunLike.congr_fun hleft a).trans rfl
    have hlb : ψ (φ b) = b := (DFunLike.congr_fun hleft b).trans rfl
    calc
      a = ψ (φ a) := hla.symm
      _ = ψ (φ b) := congrArg ψ hab
      _ = b := hlb
  · intro b
    exact ⟨ψ b, (DFunLike.congr_fun hright b).trans rfl⟩

/-- The finite-open factorization of an away localization `Bg` of the target induced by one of
the target itself.  The intermediate algebra is unchanged; the spectrum of `Bg` is an open
subspace of that of the target, hence again of that of the intermediate algebra. -/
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
  refine {
    middle := F.middle
    commRingMiddle := F.commRingMiddle
    algebraMiddle := F.algebraMiddle
    algebraTarget := inferInstance
    scalarTower := inferInstance
    finite_middle := F.finite_middle
    isOpenEmbedding_comap := by
      convert F.isOpenEmbedding_comap.comp
        (PrimeSpectrum.localization_away_isOpenEmbedding Bg g) using 1
      rw [← PrimeSpectrum.comap_comp]
      rfl
    awayMap_bijective := by
      intro c hc
      have hcb : (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum F.middle)) ⊆
          Set.range (PrimeSpectrum.comap (algebraMap F.middle B)) := by
        intro p hp
        obtain ⟨q, hq⟩ := hc hp
        refine ⟨PrimeSpectrum.comap (algebraMap B Bg) q, ?_⟩
        apply PrimeSpectrum.ext
        change Ideal.comap (algebraMap F.middle B)
          (Ideal.comap (algebraMap B Bg) q.asIdeal) = p.asIdeal
        rw [Ideal.comap_comap]
        rw [← IsScalarTower.algebraMap_eq F.middle B Bg]
        exact congrArg PrimeSpectrum.asIdeal hq
      have hF := F.awayMap_bijective c hcb
      have hunit := unit_image_of_range_localization (g := g) (F := F) c hc
      have hB := awayMap_bijective_if_unit (B := B) (Bg := Bg) g
        (algebraMap F.middle B c) hunit
      let T₁ := Localization.Away (algebraMap B Bg (algebraMap F.middle B c))
      let T₂ := Localization.Away (algebraMap F.middle Bg c)
      have heq : algebraMap B Bg (algebraMap F.middle B c) =
          algebraMap F.middle Bg c :=
        (IsScalarTower.algebraMap_apply F.middle B Bg c).symm
      have : IsLocalization.Away (algebraMap F.middle Bg c) T₁ := by
        rw [← heq]
        infer_instance
      let e : T₁ ≃ₐ[Bg] T₂ := IsLocalization.algEquiv
        (.powers (algebraMap F.middle Bg c)) T₁ T₂
      have hcomp :
          e.toRingEquiv.toRingHom.comp
            ((Localization.awayMap (algebraMap B Bg) (algebraMap F.middle B c)).comp
              (Localization.awayMap (algebraMap F.middle B) c)) =
          Localization.awayMap (algebraMap F.middle Bg) c := by
        apply IsLocalization.ringHom_ext (.powers c)
        ext d
        simpa [T₁, T₂, e, heq, Localization.awayMap, IsLocalization.Away.map] using
          (congrArg (algebraMap Bg T₂)
            (IsScalarTower.algebraMap_apply F.middle B Bg d)).symm
      rw [← hcomp]
      exact e.toRingEquiv.bijective.comp (hB.comp hF)
  }

end DCAG.Discriminant
