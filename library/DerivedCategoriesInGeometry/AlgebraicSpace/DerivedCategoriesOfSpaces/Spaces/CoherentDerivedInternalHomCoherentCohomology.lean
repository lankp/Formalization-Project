/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentDerivedInternalHomCoherentCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSliceInstances
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.FlatIsomorphism
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CoherentCohomologyEquivalence
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectSourceCoherence
public import Preliminaries.CohomologyOnSites.Localization.RestrictionKInjectiveEssentiallySmall
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.CohomologyOnSites.TorAmplitude.PerfectnessCriterion
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernelsOfSize
public import Preliminaries.ModulesOnSites.Stacks.ChartLocalRestrictionIdentification
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationSiteEquivalence
import Preliminaries.Tags.StacksAttribute

/-!
# The derived internal Hom of coherent complexes on an algebraic space

## Main results

* `AlgebraicGeometry.Space.isCoherentOnSite_homology_sheafHomComplex`: let `A` be a bounded above
  and `J` a bounded below K-injective complex on a locally Noetherian algebraic space, both with
  coherent cohomology. Then the internal Hom complex of `A` and `J` has coherent cohomology.

## Implementation notes

The internal Hom complex of `A` and `J` has sections in a larger universe than `A` and `J`.

## References

* [Stacks Project, Tag 0D0S](https://stacks.math.columbia.edu/tag/0D0S)
* [Stacks Project, Tag 01BW](https://stacks.math.columbia.edu/tag/01BW)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry.RingedSite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe t u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- The small étale site of an algebraic space is essentially small. -/
local instance essentiallySmall_site :
    EssentiallySmall.{u} (smallEtaleRingedSite B S hS X.1 X.2).C :=
  smallEtaleRingedSite_essentiallySmall B S hS X.1 X.2

/-- The slices of the small étale site of an algebraic space are essentially small. -/
local instance essentiallySmall_site_over (V : (smallEtaleRingedSite B S hS X.1 X.2).C) :
    EssentiallySmall.{u} ((smallEtaleRingedSite B S hS X.1 X.2).over V).C :=
  inferInstanceAs (EssentiallySmall.{u} (Over V))

/-- A bounded above complex with coherent cohomology on a locally Noetherian algebraic space is
`m`-pseudo-coherent for every `m`. -/
private theorem isPseudoCoherentComplexFrom_of_isCoherentOnSite_homology
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (d m : ℤ) (A : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    [CochainComplex.IsStrictlyLE A d] (hA : ∀ i, SheafOfModules.IsCoherentOnSite (A.homology i)) :
    IsPseudoCoherentComplexFrom.{u + 1, u, u, u} (smallEtaleRingedSite B S hS X.1 X.2) A m := by
  let _ := HasDerivedCategory.standard (Modules.{u, u} B S hS X.1 X.2)
  refine isPseudoCoherentComplexFrom_of_iso _ (DerivedCategory.Q.obj A) m
    (isPseudoCoherentFrom_of_isCoherentOnSite_homology_of_isBoundedAbove B S hS X.1 X.2 hN
      (DerivedCategory.Q.obj A) m (fun i _ => ?_) ⟨d, fun i hi => ?_⟩) A (Iso.refl _)
  · exact DCAG.SheafOfModules.isCoherentOnSite_of_iso
      ((DerivedCategory.homologyFunctorFactors (Modules.{u, u} B S hS X.1 X.2) i).app A).symm (hA i)
  · exact IsZero.of_iso (CochainComplex.exactAt_of_isLE A d i hi).isZero_homology
      ((DerivedCategory.homologyFunctorFactors (Modules.{u, u} B S hS X.1 X.2) i).app A)

/-- Let `J` be a bounded below K-injective complex with coherent cohomology. If `A` has over the
étale chart `V` an approximation by a strictly perfect complex in degrees `≥ b - n - 1`, then the
`n`-th cohomology of the internal Hom complex of `A` and `J` is coherent over `V`. -/
private theorem isCoherentOnSite_over_homology_sheafHomComplex (b n : ℤ)
    (A J : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ) [CochainComplex.IsKInjective J]
    [CochainComplex.IsStrictlyGE J b] (hJ : ∀ i, SheafOfModules.IsCoherentOnSite (J.homology i))
    (V : (smallEtaleRingedSite B S hS X.1 X.2).C)
    {P : CochainComplex (SheafOfModules.{u}
      ((ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over V)) ℤ}
    (hP : IsStrictlyPerfect ((ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).over V) P)
    (α : P ⟶ restrictComplex (smallEtaleRingedSite B S hS X.1 X.2) A V)
    (hcone : ∀ i, b - n - 1 ≤ i → IsZero ((CochainComplex.mappingCone α).homology i)) :
    SheafOfModules.IsCoherentOnSite
      (((sheafHomComplex (smallEtaleRingedSite B S hS X.1 X.2) A J).obj.homology n).over V) := by
  let R := smallEtaleRingedSite B S hS X.1 X.2
  let Jres : CochainComplex (SheafOfModules.{u} (ringSheaf (R.over V).O)) ℤ :=
    restrictComplex R J V
  have : CochainComplex.IsKInjective Jres :=
    DCAG.Cohomology.Localization.isKInjective_over_of_essentiallySmall R.J (ringSheaf R.O) V J
  have : CochainComplex.IsStrictlyGE Jres b := (CochainComplex.isStrictlyGE_iff Jres b).2
    fun i hi => (SheafOfModules.overFunctor.{u} (ringSheaf R.O) V).map_isZero
      ((CochainComplex.isStrictlyGE_iff J b).1 inferInstance i hi)
  have hJres (q : ℤ) : SheafOfModules.IsCoherentOnSite (Jres.homology q) :=
    DCAG.SheafOfModules.isCoherentOnSite_of_iso
      ((DCAG.Homology.exactHomologyIso
        (SheafOfModules.overFunctor.{u} (ringSheaf R.O) V) q).app J).symm
      (DCAG.SheafOfModules.isCoherentOnSite_over (J.homology q) (hJ q) V)
  exact DCAG.SheafOfModules.isCoherentOnSite_of_iso
    (((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).mapIso
      (sheafHomRestrictionComplexIso R V A J)).symm ≪≫
      (DCAG.Homology.exactHomologyIso
        (SheafOfModules.overFunctor.{u + 1} (ringSheaf R.O) V) n).app (sheafHomComplex R A J).obj)
    (isCoherentOnSite_homology_sheafHomComplex_of_approximation (R.over V) hP α Jres
      (b - n - 1) b n hcone hJres (by lia))

/-- Let `X` be a locally Noetherian algebraic space, `A` a complex in degrees `≤ d` and `J` a
K-injective complex in degrees `≥ b`, both with coherent cohomology. Then the internal Hom complex
of `A` and `J` has coherent cohomology. -/
theorem isCoherentOnSite_homology_sheafHomComplex
    (hN : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (d b : ℤ) (A J : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    [CochainComplex.IsStrictlyLE A d] [CochainComplex.IsKInjective J]
    [CochainComplex.IsStrictlyGE J b]
    (hA : ∀ i, SheafOfModules.IsCoherentOnSite (A.homology i))
    (hJ : ∀ i, SheafOfModules.IsCoherentOnSite (J.homology i)) (n : ℤ) :
    SheafOfModules.IsCoherentOnSite
      ((sheafHomComplex (smallEtaleRingedSite B S hS X.1 X.2) A J).obj.homology n) := by
  classical
  have hpc :=
    isPseudoCoherentComplexFrom_of_isCoherentOnSite_homology B S hS X hN d (b - n - 1) A hA
  choose Sv hSv hdata using fun U : (smallEtaleRingedSite B S hS X.1 X.2).C =>
    exists_isApproximation_mappingCone hpc U
  refine (DCAG.SheafOfModules.isCoherentOnSite_iff_exists_cover_isCoherentOnSite
    (smallEtaleRingedSite B S hS X.1 X.2) _).2
    ⟨Σ U : (smallEtaleRingedSite B S hS X.1 X.2).C,
        Σ V : (smallEtaleRingedSite B S hS X.1 X.2).C, {f : V ⟶ U // Sv U f},
      fun i => i.2.1, fun W => ?_, ?_⟩
  · refine (smallEtaleRingedSite B S hS X.1 X.2).J.superset_covering ?_ (hSv W)
    rintro Z g ⟨Z', a, c, hc, rfl⟩
    exact ⟨⟨W, Z', ⟨c, hc⟩⟩, ⟨a⟩⟩
  · rintro ⟨U, V, f, hf⟩
    obtain ⟨P, hP, -, α, -, hcone⟩ := hdata U f hf
    exact isCoherentOnSite_over_homology_sheafHomComplex B S hS X b n A J hJ V hP α hcone

end AlgebraicGeometry.Space

end
