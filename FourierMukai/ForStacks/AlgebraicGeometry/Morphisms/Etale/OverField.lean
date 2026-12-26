/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.OverField
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.EmbeddedResolution.CartierInverseImageCounterexamples
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.ImpliedProperties.LocalDomain
public import StacksFrontier.RingTheory.NodalChart.Regularity

/-!
# Quasi-compact étale schemes over a field

A quasi-compact scheme étale over a field `k` is a finite disjoint union of spectra of finite
separable field extensions of `k`.  In particular it is affine and regular.

## Main results

* `AlgebraicGeometry.exists_finite_iso_coproduct_spectra_of_etale`: the finite decomposition.
* `AlgebraicGeometry.isAffine_of_etale_of_field`, `AlgebraicGeometry.isRegular_of_etale_of_field`: a
  quasi-compact étale scheme over a field is affine and regular.

## References

* [Stacks Project, Tag 02GL](https://stacks.math.columbia.edu/tag/02GL)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {U : Scheme.{u}} (f : U ⟶ Spec (.of k)) [Etale f] [CompactSpace U]

include f in
/-- A quasi-compact scheme étale over a field is a finite disjoint union of spectra of finite
separable field extensions ([Stacks, Tag 02GL]; AxiomMath's
`etale_iff_iso_coproduct_spectra_finite_separable`, with the finiteness of the union). -/
theorem exists_finite_iso_coproduct_spectra_of_etale :
    ∃ (I : Type u) (_ : Finite I) (K : I → Type u) (_ : ∀ i, Field (K i))
      (_ : ∀ i, Algebra k (K i)), (∀ i, Module.Finite k (K i)) ∧
        (∀ i, Algebra.IsSeparable k (K i)) ∧ Nonempty (U ≅ ∐ fun i ↦ Spec (.of (K i))) := by
  obtain ⟨I, K, hK, hAlg, hFin, hSep, e, -⟩ :=
    (etale_iff_iso_coproduct_spectra_finite_separable k f).1 inferInstance
  refine ⟨I, ?_, K, hK, hAlg, hFin, hSep, ⟨e⟩⟩
  let h : U ≃ₜ Σ i, Spec (.of (K i)) := e.schemeIsoToHomeo.trans (sigmaMk _).symm
  have : CompactSpace (Σ i, Spec (.of (K i))) := h.compactSpace
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have hs : Function.Surjective (Sigma.fst : (Σ i, Spec (.of (K i))) → I) :=
    fun i ↦ ⟨⟨i, (inferInstance : Nonempty (Spec (.of (K i)))).some⟩, rfl⟩
  have hc : Continuous (Sigma.fst : (Σ i, Spec (.of (K i))) → I) :=
    continuous_sigma fun _ ↦ continuous_const
  have : CompactSpace I := hs.compactSpace hc
  exact finite_of_compact_of_discrete

include f in
/-- A quasi-compact scheme étale over a field is affine. -/
theorem isAffine_of_etale_of_field : IsAffine U := by
  obtain ⟨I, _, K, _, _, -, -, ⟨e⟩⟩ := exists_finite_iso_coproduct_spectra_of_etale k f
  exact .of_isIso e.hom

include f in
/-- A quasi-compact scheme étale over a field is regular: it is a disjoint union of spectra of
fields. -/
theorem isRegular_of_etale_of_field : IsRegular U := by
  obtain ⟨I, _, K, _, _, -, -, ⟨e⟩⟩ := exists_finite_iso_coproduct_spectra_of_etale k f
  exact IsRegular.of_iso e (Stacks.ResolutionOfSurfaces.isRegular_sigma _ fun i ↦
    Stacks.isRegular_spec_of_isRegularRing (K i))

end AlgebraicGeometry
