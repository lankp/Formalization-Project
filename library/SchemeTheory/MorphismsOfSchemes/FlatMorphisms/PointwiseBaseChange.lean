/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FlatMorphisms/PointwiseBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import Preliminaries.CommutativeAlgebra.IntegralClosure.AlmostIntegral
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.IrreducibleFibres
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DividedPowerAlgebra.Ring.Basic
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
public import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.Topology.Constructible.MeetConstructible
public import Preliminaries.Topology.OpensMapFinal
public import Preliminaries.Topology.Spectral.ConstructibleProfinite
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
public import SchemeTheory.ConstructionsOfSchemes.Nagata
public import SchemeTheory.Descent.ModuleFiniteness.FiniteType
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
public import SchemeTheory.LimitsOfSchemes.FlatImageSystem
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
public import SchemeTheory.LimitsOfSchemes.IntegralFamily
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.LimitsOfSchemes.LocalSchemesFpqcCover.Basic
public import SchemeTheory.LimitsOfSchemes.Perfect.Limits
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.FiniteNeighborhood
public import SchemeTheory.MoreOnMorphisms.Morphisms.Flat.FibrewiseFiber
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Comp
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.MorphismsOfSchemes.GeometricComponents
public import SchemeTheory.PropertiesOfSchemes.AlgebraFibreProductQcoh.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.PointwiseOpenLocus
public import SchemeTheory.MoreOnMorphisms.Morphisms.FlatMorphisms.FlatLocusBaseChange
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterion
public import Preliminaries.Tags.StacksAttribute

/-!
# Flatness at a point under base change

* `AlgebraicGeometry.isFlatAt_of_isPullback`: flatness of a morphism of schemes at a point is stable
  under base change.

## References

* [Stacks Project, Tag 047C](https://stacks.math.columbia.edu/tag/047C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Precomposing with an isomorphism of schemes does not affect flatness at a point. -/
public theorem isFlatAt_comp_of_isIso {P Q A : Scheme.{u}} (e : P ⟶ Q) [IsIso e]
    (q : Q ⟶ A) (t : P) (hflat : IsFlatAt q.toLRSHom.toShHom (e t)) :
    IsFlatAt (e ≫ q).toLRSHom.toShHom t := by
  have hbij : Function.Bijective (e.stalkMap t).hom := ConcreteCategory.bijective_of_isIso _
  have hcomp : ((q.stalkMap (e t) ≫ e.stalkMap t).hom).Flat := by
    rw [CommRingCat.hom_comp]
    exact (RingHom.Flat.comp_iff_of_bijective_left hbij).mpr hflat
  have heq := congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp e q t)
  change ((e ≫ q).stalkMap t).hom.Flat
  exact heq ▸ hcomp

/-- In a cartesian square with projections `p : P ⟶ A` and `q : P ⟶ X'`, the morphism `p` is flat at
`t` if `f : X' ⟶ Y'` is flat at `q t`. -/
public theorem isFlatAt_of_isPullback {P A X' Y' : Scheme.{u}} {p : P ⟶ A} {q : P ⟶ X'}
    {w : A ⟶ Y'} {f : X' ⟶ Y'} (hsq : IsPullback p q w f) (t : P)
    (hflat : IsFlatAt f.toLRSHom.toShHom (q t)) :
    IsFlatAt p.toLRSHom.toShHom t := by
  have hsnd : (pullback.snd w f) (hsq.isoPullback.hom t) = q t := by
    rw [← Scheme.Hom.comp_apply, hsq.isoPullback_hom_snd]
  have hbase : IsFlatAt (pullback.fst w f).toLRSHom.toShHom (hsq.isoPullback.hom t) :=
    isFlatAt_pullback_fst_of_isFlatAt w f _ (by rwa [hsnd])
  exact hsq.isoPullback_hom_fst ▸
    isFlatAt_comp_of_isIso hsq.isoPullback.hom (pullback.fst w f) t hbase

end AlgebraicGeometry
