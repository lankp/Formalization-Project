/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/Descending/ConstructibleImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet

/-!
# Constructible sets as images of affine schemes

A constructible subset of an affine scheme is the image of a morphism from an affine scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Filter Opposite

universe u

namespace AlgebraicGeometry

/-- A constructible subset of an affine scheme is the set-theoretic image of a morphism from an
affine quasi-compact scheme. -/
lemma exists_affine_scheme_with_range {X : Scheme.{u}} [IsAffine X] {s : Set X}
    (hs : Topology.IsConstructible s) :
    ∃ (T : Scheme.{u}) (_ : IsAffine T) (_ : CompactSpace T) (t : T ⟶ X),
      Set.range t.base = s := by
  let e := X.isoSpec.hom.homeomorph
  have hs' : Topology.IsConstructible (e '' s) :=
    hs.image_of_isOpenEmbedding e.isOpenEmbedding (by rw [e.surjective.range_eq]; exact .univ)
  obtain ⟨S, inst, f, hf⟩ := PrimeSpectrum.exists_range_eq_of_isConstructible hs'
  let : CommRing S := inst
  refine ⟨Spec (.of S), inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom f) ≫ X.isoSpec.inv, ?_⟩
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  change X.isoSpec.inv.base '' Set.range (PrimeSpectrum.comap f) = s
  change Set.range (PrimeSpectrum.comap f) = e '' s at hf
  calc
    X.isoSpec.inv.base '' Set.range (PrimeSpectrum.comap f) =
        X.isoSpec.inv.base '' (e '' s) := by congr 1
    _ = s := by ext x; simp [e]

end AlgebraicGeometry
