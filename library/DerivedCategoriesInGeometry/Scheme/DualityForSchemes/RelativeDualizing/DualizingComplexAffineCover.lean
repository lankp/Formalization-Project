/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DualizingComplexAffineCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.EventualExtVanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineDerivedPresentation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationAwayDualizing
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationHomology
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.IndexHomUniverse
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Dualizing complexes on an affine open cover: the reduction

If `K` is given by dualizing complexes on the members of one affine open cover, it is on all affine
opens, as soon as the property passes to basic opens and descends from basic opens that cover.
This is the affine communication lemma.

## Main results

* `DCAG.Duality.isDualizingComplex_of_affineOpenCover`: the reduction ([Stacks, Tag 0A86], in the
  proof).

## References

* [Stacks Project, Tag 0A86](https://stacks.math.columbia.edu/tag/0A86)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u w

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.Duality

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]

/-- A complex that is given by dualizing complexes on the members of an affine open cover is a
dualizing complex, if this property passes to basic opens (`hbasicOpen`) and descends from basic
opens that cover (`hspan`). -/
theorem isDualizingComplex_of_affineOpenCover {K : DerivedCategory X.Modules}
    (hbasicOpen : ∀ (V : X.affineOpens) (f : Γ(X, V.1)),
      HasDualizingModelOn K V.1 V.2 →
        HasDualizingModelOn K (X.affineBasicOpen f).1 (X.affineBasicOpen f).2)
    (hspan : ∀ (V : X.affineOpens) (s : Finset Γ(X, V.1)),
      Ideal.span (s : Set Γ(X, V.1)) = ⊤ →
        (∀ f : s, HasDualizingModelOn K (X.affineBasicOpen f.1).1
          (X.affineBasicOpen f.1).2) → HasDualizingModelOn K V.1 V.2)
    {ι : Type*} (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤)
    (h : ∀ i, HasDualizingModelOn K (U i) (hU i)) :
    IsDualizingComplex K := fun V hV ↦
  of_affine_open_cover (P := fun W ↦ HasDualizingModelOn K W.1 W.2)
    (fun i ↦ ⟨U i, hU i⟩) (by simpa using hcov) ⟨V, hV⟩
    (fun W f hW ↦ hbasicOpen W f hW) (fun W s hs hW ↦ hspan W s hs hW) h

end DCAG.Duality
