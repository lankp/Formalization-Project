/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SectionSpaceFinitePart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.AlgebraicSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SectionOpenImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartSquares
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteMorphismSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparatedTfae
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Base change of étale morphisms

A base change of an étale morphism of algebraic spaces is étale.

## References

* [Stacks Project, Tag 03KP](https://stacks.math.columbia.edu/tag/03KP)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
* [Stacks Project, Tag 03ZS](https://stacks.math.columbia.edu/tag/03ZS)
* [Stacks Project, Tag 04PC](https://stacks.math.columbia.edu/tag/04PC)
* [Stacks Project, Tag 05XR](https://stacks.math.columbia.edu/tag/05XR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-- A base change of an étale morphism of algebraic spaces is étale. -/
theorem isEtale_of_isPullback_of_isAlgebraicSpace (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {A C D E : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {a : A ⟶ C} {b : A ⟶ D} {g : C ⟶ E} {f : D ⟶ E} (sq : IsPullback a b g f)
    (hA : IsAlgebraicSpace B S hS A) (hC : IsAlgebraicSpace B S hS C)
    (hD : IsAlgebraicSpace B S hS D) (hE : IsAlgebraicSpace B S hS E)
    (hf : IsEtale B S hS f) : IsEtale B S hS a :=
  (isEtale_iff_holdsOnEveryEtaleChart B S hS hA hC a).2
    (holdsOnEveryEtaleChart_of_isPullback_of_descent B S hS
      AlgebraicGeometry.Etale.etale_isStableUnderBaseChange
      ⟨fun f g hf hg ↦ by have := hf; have := hg; infer_instance⟩ (fun _ hi ↦ hi)
      (fun α k hα hαet h ↦ by
        have := hα
        have := hαet
        have := h
        exact DCAG.Etale.etale_of_comp_surjective_etale α k)
      sq hD hE ((isEtale_iff_holdsOnEveryEtaleChart B S hS hD hE f).1 hf))

variable (B : BigFppfSite.{u}) (U : Scheme.{u}) (hU : B.Contains U)

end AlgebraicGeometry.Space

end
