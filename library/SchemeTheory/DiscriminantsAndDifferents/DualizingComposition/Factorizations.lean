/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/DualizingComposition/Factorizations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.Tactic.Basify
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModule

/-!
# The target of a finite-open factorization over the intermediate algebra

Let `A → B' → B` be a finite-open factorization. The algebra `B` is of finite type and quasi-finite
over `B'`.

## Main definitions

* `DCAG.Discriminant.dualizingModule.factorizationTargetCover`: the elements of the target that
  generate a distinguished open contained in the image of the spectrum of the intermediate algebra.

## Main results

* `DCAG.Discriminant.dualizingModule.factorizationTargetCover_span`: the distinguished opens coming
  from the intermediate algebra cover the spectrum of the target, i.e. the corresponding elements
  generate the unit ideal.
* `DCAG.Discriminant.dualizingModule.finiteType_of_finiteOpenFactorization`: the target of a
  finite-open factorization is of finite type over the intermediate algebra.
* `DCAG.Discriminant.dualizingModule.quasiFinite_of_span_eq_top`: an algebra is quasi-finite as soon
  as it is quasi-finite after inverting each element of a set generating the unit ideal.
* `DCAG.Discriminant.dualizingModule.quasiFinite_of_finiteOpenFactorization`: the target of a
  finite-open factorization is quasi-finite over the intermediate algebra.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x y

namespace DCAG.Discriminant

namespace dualizingModule

/-- The elements of the target that generate a distinguished open contained in the image of the
spectrum of the intermediate algebra. -/
def factorizationTargetCover {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, w} A B) : Set B :=
  {b | ∃ g : F.middle,
    (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum F.middle)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap F.middle B)) ∧
    algebraMap F.middle B g = b}

/-- The distinguished opens coming from the intermediate algebra cover the spectrum of the target,
i.e. the corresponding elements generate the unit ideal. -/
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

/-- On a distinguished open coming from the intermediate algebra, the target is an away localization
of the intermediate algebra. -/
private lemma nonempty_away_algEquiv {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, w} A B) (g : F.middle)
    (hg : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum F.middle)) ⊆
      Set.range (PrimeSpectrum.comap (algebraMap F.middle B))) :
    Nonempty (Localization.Away g ≃ₐ[F.middle] Localization.Away (algebraMap F.middle B g)) :=
  ⟨AlgEquiv.ofBijective (Localization.awayMapₐ (Algebra.ofId F.middle B) g)
    (F.awayMap_bijective g hg)⟩

/-- The target of a finite-open factorization is of finite type over the intermediate algebra. -/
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

attribute [local instance high] Algebra.TensorProduct.leftAlgebra Algebra.toModule
    IsScalarTower.right in
/-- Let `r ∈ S` avoid a prime of the fibre of `S` over `P`. Then the localization of the fibre at
this prime receives a map from the fibre of `S_r`. -/
private lemma exists_comp_fiber_map_eq {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] (P : Ideal R) [P.IsPrime] (J : Ideal (P.Fiber S)) [J.IsPrime] (r : S)
    (hr : r ∉ J.comap (Algebra.TensorProduct.includeRight : S →ₐ[R] P.Fiber S)) :
    ∃ ψ : P.Fiber (Localization.Away r) →ₐ[P.ResidueField] Localization.AtPrime J,
      ψ.comp (Algebra.TensorProduct.map (.id _ _) (IsScalarTower.toAlgHom R S _)) =
        IsScalarTower.toAlgHom _ _ _ := by
  let ψ : P.Fiber (Localization.Away r) →ₐ[P.ResidueField] Localization.AtPrime J :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) ⟨IsLocalization.map (M := .powers r)
      (T := J.primeCompl) _ Algebra.TensorProduct.includeRight.toRingHom (by
      simpa [Submonoid.powers_le] using! hr), by
      simp [IsScalarTower.algebraMap_apply R S (Localization.Away r),
        -Algebra.TensorProduct.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply R _ (Localization.AtPrime J)]⟩ (fun _ _ ↦ .all _ _)
  exact ⟨ψ, by ext; simp [ψ]⟩

/-- An algebra is quasi-finite as soon as it is quasi-finite after inverting each element of a set
generating the unit ideal. -/
lemma quasiFinite_of_span_eq_top {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S]
    (s : Set S) (hs : Ideal.span s = ⊤)
    (H : ∀ r ∈ s, Algebra.QuasiFinite R (Localization.Away r)) :
    Algebra.QuasiFinite R S := by
  obtain ⟨t, ht, hspan⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  refine ⟨fun P _ ↦ ?_⟩
  have (r : t) : Module.Finite P.ResidueField (P.Fiber (Localization.Away r.1)) := by
    have := H r.1 (ht r.2)
    infer_instance
  let φ (r : t) : P.Fiber S →ₐ[P.ResidueField] P.Fiber (Localization.Away r.1) :=
    Algebra.TensorProduct.map (.id _ _) (IsScalarTower.toAlgHom _ _ _)
  let f : P.Fiber S →ₐ[P.ResidueField] Π r : t, P.Fiber (Localization.Away r.1) := AlgHom.pi φ
  have : IsNoetherian P.ResidueField (Π r : t, P.Fiber (Localization.Away r.1)) :=
    isNoetherian_of_isNoetherianRing_of_finite ..
  suffices Function.Injective f from .of_injective f.toLinearMap this
  rw [injective_iff_map_eq_zero]
  refine fun a ha ↦ eq_zero_of_localization _ fun J hJ ↦ ?_
  let I := (PrimeSpectrum.primesOverOrderIsoFiber R S P).symm ⟨J, inferInstance⟩
  have : ¬ (t : Set S) ⊆ I.1 := fun h ↦
    Ideal.IsPrime.ne_top' (top_le_iff.mp (hspan.symm.trans_le (Ideal.span_le.mpr h)))
  obtain ⟨r, hrt, hrI⟩ := Set.not_subset.mp this
  obtain ⟨ψ, hψ⟩ := exists_comp_fiber_map_eq P J r hrI
  exact congr($hψ a).symm.trans
    (show ψ (f a ⟨r, hrt⟩) = 0 by simp only [ha, Pi.zero_apply, map_zero])

/-- The target of a finite-open factorization is quasi-finite over the intermediate algebra. -/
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
