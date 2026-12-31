/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/GenericPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.LocalProperties.GenericPoints
public import SchemeTheory.Divisors.Transform.InverseImageCentre

/-!
# The generic points of a blowup

The blowup of a scheme `X` in an ideal maps the generic points of its irreducible components
bijectively to those of `X` outside the center.

## Main results

* `AlgebraicGeometry.notMem_support_of_mem_genericPoints_of_isEffectiveCartierDivisor`
* `AlgebraicGeometry.bijOn_genericPoints_blowUpToBase`

## References

* [Stacks Project, Tag 0BFM](https://stacks.math.columbia.edu/tag/0BFM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- An open immersion maps generic points of irreducible components to such points. -/
private theorem apply_mem_genericPoints {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {x : X}
    (hx : x ∈ genericPoints X) : f x ∈ genericPoints Y :=
  genericPoints_image_of_generalizingMap f.base f.isOpenEmbedding.generalizingMap hx

/-- A point whose image under an open immersion is the generic point of a component is one. -/
private theorem mem_genericPoints_of_apply_mem {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {x : X} (hx : f x ∈ genericPoints Y) : x ∈ genericPoints X :=
  _root_.mem_genericPoints_of_mem_genericPoints_image f.base f.continuous
    f.isOpenEmbedding.injective hx

/-- An effective Cartier divisor contains no generic point of an irreducible component. -/
theorem notMem_support_of_mem_genericPoints_of_isEffectiveCartierDivisor {X : Scheme.{u}}
    (I : X.IdealSheafData) (hI : DCAG.Divisors.IsEffectiveCartierDivisor I) {x : X}
    (hx : x ∈ genericPoints X) : x ∉ I.supportSet := by
  intro hxI
  obtain ⟨U, hU, hxU, f, hf, e, he⟩ :=
    (DCAG.Divisors.isEffectiveCartierDivisor_iff_affineLocal I).mp hI x hxI
  set p := hU.primeIdealOf ⟨x, hxU⟩ with hp
  have hsub : (I.ideal ⟨U, hU⟩ : Set Γ(X, U)) ⊆ p.asIdeal := by
    have hz : hU.fromSpec p ∈ X.zeroLocus (U := U) (I.ideal ⟨U, hU⟩) := by
      rw [hp, hU.fromSpec_primeIdealOf]
      exact (Scheme.IdealSheafData.mem_supportSet_iff_of_mem (U := ⟨U, hU⟩) hxU).mp hxI
    exact (hU.fromSpec_preimage_zeroLocus (I.ideal ⟨U, hU⟩)).subset hz
  have hfp : f ∈ p.asIdeal := by
    refine hsub ?_
    rw [DCAG.Divisors.ideal_eq_quotient_of_chart I U hU _ e he]
    exact Ideal.subset_span (Set.mem_singleton f)
  have hmin : p.asIdeal ∈ minimalPrimes Γ(X, U) := by
    have hgen : p ∈ genericPoints (PrimeSpectrum Γ(X, U)) :=
      _root_.mem_genericPoints_of_mem_genericPoints_image hU.fromSpec.base
        hU.fromSpec.continuous hU.fromSpec.isOpenEmbedding.injective
        (by rw [hp, hU.fromSpec_primeIdealOf]; exact hx)
    simpa using
      (PrimeSpectrum.vanishingIdeal_mem_minimalPrimes (s := ({p} : Set _))).2 hgen
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hfp hmin
    (isRegular_iff_mem_nonZeroDivisors.mp hf)

/-- A generic point of an irreducible component of the blowup lies over the complement of the
center. -/
private theorem mem_preimage_compl_support_of_mem_genericPoints {X : Scheme.{u}}
    (I : X.IdealSheafData) {y : blowUp I} (hy : y ∈ genericPoints (blowUp I)) :
    y ∈ blowUpToBase I ⁻¹ᵁ ⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩ := by
  have h : y ∉ (exceptionalIdeal I).support := by
    simpa only [Scheme.IdealSheafData.mem_supportSet_iff_mem_support] using
      notMem_support_of_mem_genericPoints_of_isEffectiveCartierDivisor (exceptionalIdeal I)
        (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I) hy
  rwa [exceptionalIdeal, Scheme.IdealSheafData.support_comap] at h

/-- The blowup maps the generic points of its irreducible components bijectively to those generic
points of the irreducible components of the base that are not in the center. -/
@[stacks 0BFM]
theorem bijOn_genericPoints_blowUpToBase {X : Scheme.{u}} (I : X.IdealSheafData) :
    Set.BijOn (blowUpToBase I) (genericPoints (blowUp I)) (genericPoints X \ I.supportSet) := by
  set b := blowUpToBase I
  let U : X.Opens := ⟨I.supportᶜ, I.support.isClosed.isOpen_compl⟩
  let V : (blowUp I).Opens := b ⁻¹ᵁ U
  have : IsIso (b ∣_ U) := isIso_blowUp_restrict_compl_support I
  have hyV {y : blowUp I} (hy : y ∈ genericPoints (blowUp I)) : y ∈ V :=
    mem_preimage_compl_support_of_mem_genericPoints I hy
  have hcomp (z : V.toScheme) : U.ι ((b ∣_ U) z) = b (V.ι z) := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun k : V.toScheme ⟶ X ↦ k z) (morphismRestrict_ι b U)
  have hgen (z : V.toScheme) : b (V.ι z) ∈ genericPoints X ↔ V.ι z ∈ genericPoints (blowUp I) := by
    rw [← hcomp]
    exact ⟨fun h ↦ apply_mem_genericPoints V.ι (mem_genericPoints_of_apply_mem (b ∣_ U)
      (mem_genericPoints_of_apply_mem U.ι h)), fun h ↦ apply_mem_genericPoints U.ι
        (apply_mem_genericPoints (b ∣_ U) (mem_genericPoints_of_apply_mem V.ι h))⟩
  refine ⟨fun y hy ↦ ⟨(hgen ⟨y, hyV hy⟩).2 hy, fun hb ↦
    hyV hy (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mp hb)⟩, ?_, ?_⟩
  · intro y hy z hz hyz
    have hgz : (b ∣_ U) ⟨y, hyV hy⟩ = (b ∣_ U) ⟨z, hyV hz⟩ := by
      apply Subtype.ext
      change U.ι ((b ∣_ U) ⟨y, hyV hy⟩) = U.ι ((b ∣_ U) ⟨z, hyV hz⟩)
      rwa [hcomp ⟨y, hyV hy⟩, hcomp ⟨z, hyV hz⟩]
    simpa using congrArg V.ι ((b ∣_ U).isOpenEmbedding.injective hgz)
  · rintro x ⟨hxgen, hx⟩
    obtain ⟨z, hz⟩ := (b ∣_ U).surjective ⟨x, fun hxS ↦
      hx (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mpr hxS)⟩
    have hbz : b (V.ι z) = x := by
      rw [← hcomp, hz]
      exact Scheme.Opens.ι_apply _ _
    exact ⟨V.ι z, (hgen z).1 (hbz ▸ hxgen), hbz⟩

end AlgebraicGeometry

end
