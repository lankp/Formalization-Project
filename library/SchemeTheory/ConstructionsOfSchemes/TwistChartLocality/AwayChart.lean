/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/AwayChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessDevissage.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.BaseChange
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.DegreeOneCover
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.TwistedSheaf.DifferenceSequences
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.PullbackIsomorphism
public import SchemeTheory.MoreOnFlatness.ModuleMapBaseChange
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor

/-!
# The comparison map of twists on the spectra of the charts

The comparison map of twists is an isomorphism if its inverse images along the morphisms `Spec (ℬ₍ψ
f₎) ⟶ Proj ℬ`, for `f` of degree one, are.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartLocality.isIso_of_isIso_pullback_awayι`: Invertibility of a
  homomorphism of modules on `Proj ℬ` is detected by the inverse images along the chart spectra of
  the images of degree-one elements, when those images generate the irrelevant ideal of `ℬ`.
* `DCAG.AlgebraicGeometry.TwistChartLocality.isIso_projTwistComparison_of_forall_pullback_awayι` and
  `DCAG.AlgebraicGeometry.TwistChartLocality.hasPolyTwistTransport_of_forall_pullback_awayι`: the
  comparison map of twists is an isomorphism if its inverse images on the spectra of the charts are.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousIdeal HomogeneousLocalization
open DCAG.AlgebraicGeometry.ProjPolyChart (integralCoeffHom)

namespace DCAG.AlgebraicGeometry.TwistChartLocality

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-! ### The change of form -/

section AwayChart

variable {A B : Type u} {σ τ : Type u}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- Invertibility of a homomorphism of modules on `Proj ℬ` is detected by the inverse images along
the chart spectra of the images of degree-one elements, when those images generate the irrelevant
ideal of `ℬ`. -/
theorem isIso_of_isIso_pullback_awayι (ψ : 𝒜 →+*ᵍ ℬ)
    (hone : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ Ideal.span (ψ '' (𝒜 1 : Set A)))
    {M N : (AlgebraicGeometry.Proj ℬ).Modules} (φ : M ⟶ N)
    (h : ∀ (f : A) (hf : f ∈ 𝒜 1),
      IsIso ((Scheme.Modules.pullback (AlgebraicGeometry.Proj.awayι ℬ (ψ f)
        (ψ.map_mem hf) Nat.one_pos)).map φ)) :
    IsIso φ := by
  refine Scheme.Modules.isIso_of_isIso_pullback_ι
    (fun g : {g : A // g ∈ 𝒜 1} ↦ (AlgebraicGeometry.Proj.awayι ℬ (ψ g.1)
      (ψ.map_mem g.2) Nat.one_pos).opensRange) ?_ φ ?_
  · refine eq_top_iff.mpr fun y _ ↦ ?_
    obtain ⟨f, hf, hfy⟩ := exists_mem_degreeOne_notMem 𝒜 ℬ ψ hone y
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, hf⟩, ?_⟩
    rw [AlgebraicGeometry.Proj.opensRange_awayι]
    exact (AlgebraicGeometry.Proj.mem_basicOpen ℬ _ _).mpr hfy
  · intro g
    have h1 := h g.1 g.2
    rw [← Scheme.Hom.isoOpensRange_hom_ι (AlgebraicGeometry.Proj.awayι ℬ (ψ g.1)
      (ψ.map_mem g.2) Nat.one_pos)] at h1
    exact (Scheme.Modules.isIso_pullback_map_iff_of_isIso _ _).mp
      ((Scheme.Modules.isIso_pullback_comp_map_iff _ _ _).mp h1)

/-- The comparison map of twists is an isomorphism if its inverse images on the spectra of the
charts are. -/
theorem isIso_projTwistComparison_of_forall_pullback_awayι (ψ : 𝒜 →+*ᵍ ℬ)
    (hψ : ℬ₊ ≤ 𝒜₊.map ψ)
    (hone : (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ Ideal.span (ψ '' (𝒜 1 : Set A))) (n : ℤ)
    (h : ∀ (f : A) (hf : f ∈ 𝒜 1),
      IsIso ((Scheme.Modules.pullback (AlgebraicGeometry.Proj.awayι ℬ (ψ f)
          (ψ.map_mem hf) Nat.one_pos)).map
        (DCAG.ProjTwistComparison.twistMap ψ hψ n))) :
    IsIso (DCAG.ProjTwistComparison.twistMap ψ hψ n) :=
  isIso_of_isIso_pullback_awayι 𝒜 ℬ ψ hone _ h

end AwayChart

/-! ### The polynomial case -/

section Poly

open DCAG.ProjectiveCohomology

variable (S : Type u) [CommRing S] (n : ℕ)

/-- The carried hypothesis of the twist transport, reduced to the inverse images along the chart
spectra of the coordinate variables. -/
theorem hasPolyTwistTransport_of_forall_pullback_awayι
    (h : ∀ (d : ℤ) (f : MvPolynomial (Fin (n + 1)) (ULift.{u} ℤ))
      (hf : f ∈ polyGrading (ULift.{u} ℤ) n 1),
      IsIso ((Scheme.Modules.pullback (AlgebraicGeometry.Proj.awayι (polyGrading S n)
            (polyGradedMap (Fin (n + 1)) (integralCoeffHom S) f)
            ((polyGradedMap (Fin (n + 1)) (integralCoeffHom S)).map_mem hf) Nat.one_pos)).map
        (DCAG.ProjTwistComparison.twistMap (polyGradedMap (Fin (n + 1)) (integralCoeffHom S))
          (irrelevant_le_map_polyGradedMap (Fin (n + 1)) (integralCoeffHom S)) d))) :
    HasPolyTwistTransport S n :=
  hasPolyTwistTransport_of_isIso_twistMap S n fun d ↦
    isIso_projTwistComparison_of_forall_pullback_awayι (polyGrading (ULift.{u} ℤ) n)
      (polyGrading S n) (polyGradedMap (Fin (n + 1)) (integralCoeffHom S))
      (irrelevant_le_map_polyGradedMap (Fin (n + 1)) (integralCoeffHom S))
      (irrelevant_le_span_image_degreeOne_poly (ULift.{u} ℤ) S n (integralCoeffHom S)) d (h d)

end Poly

end DCAG.AlgebraicGeometry.TwistChartLocality
