/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/NoetherDifferent/Pairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Open immersions of spectra and localizations

## Main results

* `DCAG.Discriminant.specMap_isOpenImmersion`: a ring map induces an open immersion of spectra if it
  induces an open embedding and every prime of the target avoids the image of some `g` such that the
  map becomes an isomorphism after inverting `g`.
* `DCAG.Discriminant.specMap_ulift_isOpenImmersion`: a ring map induces an open immersion of spectra
  after lifting to a common universe if it induces an open embedding and becomes an isomorphism
  after inverting every element whose basic open lies in the image.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Topology

namespace DCAG.Discriminant

universe u v w x

/-- A ring map induces an open immersion of spectra if it induces an open embedding and every prime
of the target avoids the image of some `g` such that the map becomes an isomorphism after inverting
`g`. -/
theorem specMap_isOpenImmersion {C D : Type v} [CommRing C] [CommRing D] (f : C →+* D)
    (hopen : IsOpenEmbedding (PrimeSpectrum.comap f))
    (h : ∀ q : PrimeSpectrum D, ∃ g : C, f g ∉ q.asIdeal ∧
      Function.Bijective (Localization.awayMap f g)) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom f)) := by
  refine IsOpenImmersion.of_forall_source_exists _ (fun _ _ hxy ↦ hopen.injective hxy) fun q ↦ ?_
  obtain ⟨g, hg, hb⟩ := h q
  have hsq : Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away (f g)))) ≫
      Spec.map (CommRingCat.ofHom f) = Spec.map (CommRingCat.ofHom (Localization.awayMap f g)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away g))) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (IsLocalization.map_comp _).symm
  have : IsIso (CommRingCat.ofHom (Localization.awayMap f g)) :=
    (RingEquiv.ofBijective _ hb).toCommRingCatIso.isIso_hom
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away g)))) :=
    .of_isLocalization g
  refine ⟨_, Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away (f g)))),
    .of_isLocalization (f g), ?_, hsq ▸ inferInstance⟩
  exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (f g)) (f g)).ge hg

/-- A ring map that becomes an isomorphism after inverting `g` does so after lifting to other
universes. -/
private theorem awayMap_ulift_bijective {C : Type v} {D : Type w} [CommRing C] [CommRing D]
    (f : C →+* D) (g : C)
    (h : Function.Bijective (Localization.awayMap f g)) :
    Function.Bijective (Localization.awayMap f.ulift.{x, u} (ULift.up g)) := by
  constructor
  · refine Localization.awayMap_injective_iff.mpr fun a ha ↦ ?_
    obtain ⟨n, hn⟩ := Localization.awayMap_injective_iff.mp h.1 a.down (congrArg ULift.down ha)
    exact ⟨n, ULift.ext (by simpa using hn)⟩
  · refine Localization.awayMap_surjective_iff.mpr fun b ↦ ?_
    obtain ⟨a, n, ha⟩ := Localization.awayMap_surjective_iff.mp h.2 b.down
    exact ⟨⟨a⟩, n, ULift.ext (by simpa using ha)⟩

/-- A ring map induces an open immersion of spectra after lifting to a common universe if it induces
an open embedding and becomes an isomorphism after inverting every element whose basic open lies in
the image. -/
theorem specMap_ulift_isOpenImmersion {C : Type v} {D : Type w}
    [CommRing C] [CommRing D] (f : C →+* D)
    (hopen : IsOpenEmbedding (PrimeSpectrum.comap f))
    (haway : ∀ g : C,
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum C)) ⊆
        Set.range (PrimeSpectrum.comap f) →
      Function.Bijective (Localization.awayMap f g)) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom f.ulift.{max v w, max v w})) := by
  let eC : ULift.{max v w} C ≃+* C := ULift.ringEquiv
  let eD : ULift.{max v w} D ≃+* D := ULift.ringEquiv
  let hC := PrimeSpectrum.homeomorphOfRingEquiv eC
  let hD := PrimeSpectrum.homeomorphOfRingEquiv eD
  have h : PrimeSpectrum.comap f.ulift.{max v w, max v w} =
      hC.symm ∘ PrimeSpectrum.comap f ∘ hD := rfl
  refine specMap_isOpenImmersion _ (h ▸ hC.symm.isOpenEmbedding.comp
    (hopen.comp hD.isOpenEmbedding)) fun q ↦ ?_
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hp, hg⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show PrimeSpectrum.comap f (hD q) ∈ Set.range (PrimeSpectrum.comap f) from ⟨_, rfl⟩)
      hopen.isOpen_range
  exact ⟨⟨g⟩, hp, awayMap_ulift_bijective f g (haway g hg)⟩

end DCAG.Discriminant
