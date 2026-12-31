/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Integral/PreimageDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.AlgebraicGeometry.Birational.Dominant
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Tactic
public import Preliminaries.CohomologyOfSheaves.ProjectionFormulaMap.Basic
public import Preliminaries.CommutativeAlgebra.Blowup.Affine
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.ClosedSubschemeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericResidueField
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.Flat.AffinePushforward
public import SchemeTheory.MorphismsOfSchemes.Integral.Dimension
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.RelativeCycles.ModuleFamily
public import SchemeTheory.RelativeCycles.ModuleRestriction
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.Varieties.Defs.Fibre
public import SchemeTheory.Varieties.NoetherianDimensionOne.GloballyGenerated

/-!
# The dimension of a preimage under an integral morphism

## Main results

* `AlgebraicGeometry.topologicalKrullDim_preimage_le_of_isIntegralHom`: if `f : X ⟶ Y` is integral
  and `S` is closed in `Y`, then `dim f⁻¹S ≤ dim S`.

## References

* [Stacks Project, Tag 0ECG](https://stacks.math.columbia.edu/tag/0ECG)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- If `f : X ⟶ Y` is integral and `S` is a closed subset of `Y`, then `dim f⁻¹S ≤ dim S`. -/
theorem topologicalKrullDim_preimage_le_of_isIntegralHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegralHom f] {S : Set Y} (hS : IsClosed S) :
    topologicalKrullDim (f.base ⁻¹' S) ≤ topologicalKrullDim S := by
  set I : Y.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨S, hS⟩
  have hIsupp : (I.support : Set Y) = S :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal ⟨S, hS⟩
  have hJsupp : ((I.comap f).support : Set X) = f.base ⁻¹' S := by
    rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage, hIsupp]
  have h := topologicalKrullDim_le_of_isIntegralHom
    ((I.comapIso f).hom ≫ Limits.pullback.snd f I.subschemeι)
  rw [DCAG.Chow.topologicalKrullDim_subscheme, DCAG.Chow.topologicalKrullDim_subscheme,
    hIsupp, hJsupp] at h
  exact h

end AlgebraicGeometry
