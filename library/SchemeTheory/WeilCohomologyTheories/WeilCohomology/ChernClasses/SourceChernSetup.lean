/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/WeilCohomology/ChernClasses/SourceChernSetup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Preliminaries.CommutativeAlgebra.DimensionFormula.Basic
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.Existence
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SheavesOfModules.StalkTensor
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.BundleBaseChangeDegreeOne
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.TwistPullbackIso
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.FiniteLocallyFree
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.PicardClass
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.ConstructionsOfSchemes.CompactOpenSuperset
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.AffineChartSections
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.Meromorphic.DenominatorRule
public import SchemeTheory.Divisors.ProjectiveBundle.Proper
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local
public import SchemeTheory.MorphismsOfSchemes.Support.StalkIdeal
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.PropertiesOfSchemes.UnitStalk
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.Varieties.Defs.Fibre
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne
public import SchemeTheory.Varieties.NoetherianDimensionOne.GloballyGenerated

/-!
# The Picard class of an invertible module

Isomorphic invertible modules on a scheme have the same class in the Picard group.

## Main results

* `DCAG.WeilCohomology.picardClassOf_eq_of_iso`: $[\mathcal{L}] = [\mathcal{L}']$ in
  $\operatorname{Pic}(X)$ for $\mathcal{L} \cong \mathcal{L}'$.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.WeilCohomology

/-- Isomorphic invertible modules have the same class in $\operatorname{Pic}(X)$. -/
theorem picardClassOf_eq_of_iso (X : Scheme.{u}) (L L' : X.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L)
    (hL' : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L')
    (e : L ≅ L') : picardClassOf X L hL = picardClassOf X L' hL' :=
  (Scheme.picardClass_eq_iff X L L' _ _).mpr ⟨e⟩

end DCAG.WeilCohomology

end
