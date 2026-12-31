/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MonoToZeroDimensionalLocalSpectra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableDenseSchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# Monomorphisms into spectra of zero-dimensional local rings

Let `F ⟶ G` be a monomorphism of algebraic spaces, where `G` is a disjoint union of spectra of local
rings of dimension zero. Then `F` is a scheme.

## References

* [Stacks Project, Tag 06RZ](https://stacks.math.columbia.edu/tag/06RZ)
* [Stacks Project, Tag 06RV](https://stacks.math.columbia.edu/tag/06RV)
* [Stacks Project, Tag 06MG](https://stacks.math.columbia.edu/tag/06MG)
* [Stacks Project, Tag 03DP](https://stacks.math.columbia.edu/tag/03DP)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 03JI](https://stacks.math.columbia.edu/tag/03JI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Coproducts of spectra of zero-dimensional local rings -/

/-- The spectrum of a local ring of dimension zero has at most one point. -/
theorem subsingleton_primeSpectrum_of_ringKrullDim_eq_zero (A : Type u) [CommRing A]
    [IsLocalRing A] (hA : ringKrullDim A = 0) : Subsingleton (PrimeSpectrum A) :=
  have : Ring.KrullDimLE 0 A := (ringKrullDimZero_iff_ringKrullDim_eq_zero (R := A)).2 hA
  Ring.KrullDimLE.subsingleton_primeSpectrum A

/-- A disjoint union of spectra of local rings of dimension zero is discrete. -/
theorem discreteTopology_of_iso_coproduct_spec_zeroDimensional {Z : Scheme.{u}} {I : Type u}
    (A : I → CommRingCat.{u}) (hlocal : ∀ i, IsLocalRing (A i))
    (hdim : ∀ i, ringKrullDim (A i) = 0)
    (e : Z ≅ ∐ fun i : I ↦ Spec (A i)) : DiscreteTopology Z := by
  have hloc (i : I) : IsLocalRing (A i) := hlocal i
  have hsub (i : I) : Subsingleton (Spec (A i)) :=
    subsingleton_primeSpectrum_of_ringKrullDim_eq_zero (A i) (hdim i)
  have hdisc (i : I) : DiscreteTopology (Spec (A i)) := inferInstance
  have hcoprod : DiscreteTopology (∐ fun i : I ↦ Spec (A i) : Scheme.{u}) :=
    (AlgebraicGeometry.sigmaMk fun i : I ↦ Spec (A i)).discreteTopology_iff.mp inferInstance
  exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).discreteTopology_iff.mpr hcoprod

/-! ### Algebraic spaces with a discrete set of points -/

/-- A reasonable algebraic space with a discrete space of points is a scheme. -/
theorem isRepresentable_of_discreteTopology_points_of_isReasonableSpace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hreasonable : IsReasonableSpace B S hS X)
    (hdisc : DiscreteTopology (points B S hS X)) : X.IsRepresentable := by
  have := hdisc
  obtain ⟨G, hGopen, hGrep, hGdense⟩ :=
    exists_denseRange_isRepresentable_isOpenSubspace_of_isReasonableSpace B S hS hX hreasonable
  have := hGrep
  have htopiso : IsIso (Subfunctor.ι (⊤ : Subfunctor X)) :=
    (Subfunctor.eq_top_iff_isIso (⊤ : Subfunctor X)).mp rfl
  have hGrange : Set.range (pointsMap B S hS G.toFunctor G.ι) = Set.univ := by
    rw [← closure_discrete (Set.range (pointsMap B S hS G.toFunctor G.ι))]
    exact hGdense.closure_range
  have htoprange : Set.range (pointsMap B S hS (⊤ : Subfunctor X).toFunctor
      (⊤ : Subfunctor X).ι) = Set.univ :=
    Set.range_eq_univ.2
      (pointsHomeomorphOfIso B S hS (asIso (Subfunctor.ι (⊤ : Subfunctor X)))).surjective
  have hGtop : G = ⊤ :=
    eq_of_range_pointsMap_ι_eq B S hS hGopen (isOpenSubspace_top hX)
      (hGrange.trans htoprange.symm)
  have : IsIso G.ι := (Subfunctor.eq_top_iff_isIso G).mp hGtop
  exact isRepresentable_of_natIso G.toFunctor (asIso G.ι)

/-- Let `F ⟶ G` be a monomorphism of algebraic spaces, where `G` is a disjoint union of spectra of
local rings of dimension zero. Then `F` is a scheme. -/
theorem isRepresentable_of_mono_to_coproduct_spec_zeroDimensional
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F) (f : F ⟶ G)
    [Mono f] (Y : BigFppfOver B S hS) (eG : G ≅ yoneda.obj Y) (I : Type u)
    (A : I → CommRingCat.{u}) (hlocal : ∀ i, IsLocalRing (A i))
    (hdim : ∀ i, ringKrullDim (A i) = 0)
    (eY : (BigFppfOver.toScheme B S hS).obj Y ≅ ∐ fun i : I ↦ Spec (A i)) :
    F.IsRepresentable := by
  let g : F ⟶ yoneda.obj Y := f ≫ eG.hom
  have hg : Mono g :=
    have _ : Mono eG.hom := (IsIso.mono_of_iso eG.hom : Mono eG.hom)
    mono_comp f eG.hom
  have : DiscreteTopology ((BigFppfOver.toScheme B S hS).obj Y) :=
    discreteTopology_of_iso_coproduct_spec_zeroDimensional A hlocal hdim eY
  have : DiscreteTopology (points B S hS (yoneda.obj Y)) :=
    (schemePointsHomeomorph B S hS Y).discreteTopology_iff.mpr this
  have hdisc : DiscreteTopology (points B S hS F) :=
    DiscreteTopology.of_continuous_injective (continuous_pointsMap B S hS g)
      (pointsMap_injective_of_mono B S hS g)
  have hYqs : IsAbsolutelyQuasiSeparated B S hS (yoneda.obj Y) :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS (yoneda.obj Y)
      ⟨Y, inferInstance, ⟨Functor.representableByEquiv.symm (Iso.refl _)⟩⟩
  have hFqs : IsAbsolutelyQuasiSeparated B S hS F :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hF hYqs
      (isQuasiSeparated_of_mono B S hS g hg)
  exact isRepresentable_of_discreteTopology_points_of_isReasonableSpace B S hS hF
    (isReasonableSpace_of_isVeryReasonableSpace B S hS F hF
      (isVeryReasonableSpace_of_isAbsolutelyZariskiLocallyQuasiSeparated B S hS F hF
        (isAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated B S hS F hF
          hFqs))) hdisc

end AlgebraicGeometry.Space

end
