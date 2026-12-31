/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/MorphismProperty/RingHomPi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Finite products of flat ring maps

A finite family of flat ring maps `R → Sᵢ` whose spectra together cover `Spec R` gives a faithfully
flat map `R → ∏ Sᵢ`.

## Main results

* `RingHom.FaithfullyFlat.pi`: the statement above.

## References

* [Stacks Project, Tag 06NB](https://stacks.math.columbia.edu/tag/06NB)
-/

@[expose] public section

universe u v

namespace RingHom.FaithfullyFlat

/-- A finite family of flat ring maps out of `R` whose spectra jointly cover `Spec R` has a
faithfully flat product map. See also [EGA, IV 2.2.6], [SGA, 3 VIB 11.9.1]. -/
theorem pi {I : Type v} {R : Type u} [CommRing R] [_root_.Finite I]
    {S : I → Type u} [∀ i, CommRing (S i)] (f : ∀ i, R →+* S i)
    (hflat : ∀ i, (f i).Flat)
    (hsurj : ∀ p : PrimeSpectrum R, ∃ i q, PrimeSpectrum.comap (f i) q = p) :
    (RingHom.pi f).FaithfullyFlat := by
  classical
  have hpi : (RingHom.pi f).Flat := by
    algebraize [RingHom.pi f]
    let _ : ∀ i, Algebra R (S i) := fun i ↦ (f i).toAlgebra
    let _ : Fintype I := Fintype.ofFinite I
    have : Module.Flat R (DirectSum I S) :=
      Module.Flat.directSum_iff.mpr fun i ↦ RingHom.flat_algebraMap_iff.mp (hflat i)
    exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R I S).symm
  refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hpi, fun p ↦ ?_⟩
  obtain ⟨i, q, hq⟩ := hsurj p
  exact ⟨PrimeSpectrum.comap (Pi.evalRingHom S i) q, hq⟩

end RingHom.FaithfullyFlat
