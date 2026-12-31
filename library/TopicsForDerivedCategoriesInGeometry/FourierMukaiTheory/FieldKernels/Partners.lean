/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.AdjointKernels
import SchemeTheory.PropertiesOfSchemes.Noetherian
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeConvolution

/-!
# Fourier–Mukai partners over a field

Two proper schemes over a field are Fourier–Mukai partners if the integral transform of some bounded
kernel with coherent cohomology restricts to an equivalence of the bounded derived categories of
coherent sheaves.  Equivalently, this transform is an equivalence on the complexes with
quasi-coherent cohomology.

## Main results

* `DCAG.FieldKernels.areFourierMukaiPartners_iff_exists_isPartnerKernel`

## References

* [GL26], Remark 2.6

## Tags

Fourier–Mukai partner, integral transform
-/

public section

open CategoryTheory AlgebraicGeometry Limits
open DCAG.CompleteIntersection DCAG.IntegralTransform

universe u

namespace DCAG.FieldKernels

attribute [local instance 100000] HasDerivedCategory.standard

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]

/-- Proper schemes over a field are Fourier–Mukai partners if and only if there is a bounded kernel
with coherent cohomology whose integral transform is an equivalence on the complexes with
quasi-coherent cohomology ([GL26, Remark 2.6]). -/
theorem areFourierMukaiPartners_iff_exists_isPartnerKernel :
    AreFourierMukaiPartners f₁ f₂ ↔ ∃ E, IsPartnerKernel f₁ f₂ E := by
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k f₁
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k f₂
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k (pullback.fst f₁ f₂ ≫ f₁)
  constructor
  · rintro ⟨E, hE, h, h'⟩
    exact ⟨E, hE, isEquivalenceOn_derivedQuasiCoherent_fourierMukai f₁ f₂ E hE
      ⟨fun M hM ↦ h ⟨M, hM⟩, h'⟩⟩
  · rintro ⟨E, hE⟩
    obtain ⟨h, h'⟩ := hE.isEquivalenceOn_boundedCoherentDerived
    exact ⟨E, hE.mem_boundedCoherentDerived, fun M ↦ h _ M.property, h'⟩

end DCAG.FieldKernels
