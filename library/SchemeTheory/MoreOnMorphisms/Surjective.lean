/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/Surjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Preliminaries.Topology.Spectrum.Prime.Constructible.GenericFinitePresentation.ConstructibleImage
public import SchemeTheory.MoreOnMorphisms.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Nonempty generic fibre

## Main results

* `AlgebraicGeometry.exists_nonempty_open_surjective_baseChange`: a morphism of finite type to an
  irreducible scheme with nonempty generic fibre is surjective over a nonempty open.

## References

* [Stacks Project, Tag 05F5](05F5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `φ : R → S` be of finite type, with the generic point of `Spec R` in the image of `Spec S`.
Then this image contains a nonempty open of `Spec R`. -/
private theorem exists_isOpen_subset_range_comap {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : φ.FiniteType) (q : PrimeSpectrum S)
    (hq : IsGenericPoint (q.comap φ) Set.univ) :
    ∃ W : Set (PrimeSpectrum R), IsOpen W ∧ W.Nonempty ∧ W ⊆ Set.range (PrimeSpectrum.comap φ) := by
  obtain ⟨D, hDopen, hDdense, hDimg⟩ :=
    image_constructible_contains_open_dense_in_closure φ hφ Set.univ
      Topology.IsConstructible.univ (q.comap φ) ⟨q, Set.mem_univ _, rfl⟩
  have hcl : closure ({q.comap φ} : Set (PrimeSpectrum R)) = Set.univ := hq.def
  obtain ⟨W, hW, hWdense, hWD⟩ :=
    exists_open_dense_of_open_dense_subtype (s := closure ({q.comap φ} : Set (PrimeSpectrum R)))
      (by simp [hcl]) hDopen hDdense
  have : Nonempty (PrimeSpectrum R) := ⟨q.comap φ⟩
  refine ⟨W, hW, hWdense.nonempty, fun r hr ↦ ?_⟩
  obtain ⟨r', -, hr'⟩ := (hDimg ⟨⟨r, hcl.ge trivial⟩, by rwa [← hWD], rfl⟩).2
  exact ⟨r', hr'⟩

/-- A morphism of finite type to an irreducible scheme with nonempty generic fibre is surjective
over a nonempty open. -/
@[stacks 05F5, ega "IV 1.8.6" "first assertion"]
theorem exists_nonempty_open_surjective_baseChange
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace Y]
    [LocallyOfFiniteType f] [QuasiCompact f]
    (η : Y) (hη : IsGenericPoint η Set.univ) (h : Nonempty (f.fiber η)) :
    ∃ V : Y.Opens, (V : Set Y).Nonempty ∧ Surjective (pullback.snd f V.ι) := by
  obtain ⟨z⟩ := h
  have hz : f (f.fiberι η z) = η := f.apply_fiberι η z
  obtain ⟨V₀, hV₀, hηV₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (x := η) (U := ⊤) trivial
  obtain ⟨U₀, hU₀, hxU₀, hUV⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (x := f.fiberι η z) (U := f ⁻¹ᵁ V₀) (show f _ ∈ V₀ from hz.symm ▸ hηV₀)
  let φ := (f.appLE V₀ U₀ hUV).hom
  have hφ (r : Spec Γ(X, U₀)) : hV₀.fromSpec (PrimeSpectrum.comap φ r) = f (hU₀.fromSpec r) :=
    congrArg (fun g : Spec Γ(X, U₀) ⟶ Y ↦ g r)
      (IsAffineOpen.SpecMap_appLE_fromSpec f hV₀ hU₀ hUV)
  let q := hU₀.primeIdealOf ⟨_, hxU₀⟩
  have hqη : hV₀.fromSpec (PrimeSpectrum.comap φ q) = η :=
    (hφ q).trans ((congrArg f (hU₀.fromSpec_primeIdealOf ⟨_, hxU₀⟩)).trans hz)
  have hq : IsGenericPoint (PrimeSpectrum.comap φ q) Set.univ := by
    refine (hV₀.fromSpec.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image _).trans ?_
    have h : hV₀.fromSpec '' {PrimeSpectrum.comap φ q} = {η} :=
      Set.image_singleton.trans (congrArg _ hqη)
    exact (congrArg (fun s ↦ hV₀.fromSpec ⁻¹' closure s) h).trans
      ((congrArg _ hη.def).trans Set.preimage_univ)
  obtain ⟨W, hW, ⟨r, hr⟩, hWφ⟩ := exists_isOpen_subset_range_comap φ
    (LocallyOfFiniteType.finiteType_appLE f hV₀ hU₀ hUV) q hq
  refine ⟨⟨hV₀.fromSpec '' W, hV₀.fromSpec.isOpenEmbedding.isOpenMap _ hW⟩, ⟨_, r, hr, rfl⟩,
    ⟨fun y ↦ Set.mem_range.mp ?_⟩⟩
  rw [Scheme.Pullback.range_snd]
  obtain ⟨r, hr, hry⟩ := y.2
  obtain ⟨r', rfl⟩ := hWφ hr
  exact ⟨hU₀.fromSpec r', (hφ r').symm.trans hry⟩

end AlgebraicGeometry
