/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/SchemeReflect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.PushforwardReflectPseudoCoherent
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.BoundedComplexes
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pushforward along a closed immersion reflects pseudo-coherence

Let `k : Y ⟶ Z` be a closed immersion of schemes with `k_*𝒪_Y` pseudo-coherent. If `k_*A` is
`m`-pseudo-coherent, then so is `A`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_of_pushforward_mapDerivedCategory`

## References

* [Stacks Project, Tag 09VA](https://stacks.math.columbia.edu/tag/09VA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

namespace AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Let `k : Y ⟶ Z` be a closed immersion of schemes with `k_*𝒪_Y` pseudo-coherent. If `k_*A` is
`m`-pseudo-coherent, then so is `A`. -/
@[sga "6 III 1.1.1" "Sufficiency clause"]
public theorem isPseudoCoherentFrom_of_pushforward_mapDerivedCategory {Y Z : Scheme.{u}}
    (k : Y ⟶ Z) [IsClosedImmersion k]
    (hO : RingedSpace.IsPseudoCoherent (X := Z.toRingedSpace)
      ((DerivedCategory.singleFunctor Z.Modules 0).obj
        ((pushforward k).obj (SheafOfModules.unit Y.ringCatSheaf))))
    (m : ℤ) (A : DerivedCategory Y.Modules)
    (hA : RingedSpace.IsPseudoCoherentFrom (X := Z.toRingedSpace)
      ((pushforward k).mapDerivedCategory.obj A) m) :
    RingedSpace.IsPseudoCoherentFrom (X := Y.toRingedSpace) A m :=
  RingedSpace.isPseudoCoherentFrom_of_derivedPushforwardOXMod k.toLRSHom.toShHom
    (DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom k) hO m A hA

end AlgebraicGeometry.Scheme.Modules

end
