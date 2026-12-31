/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/LocallyFreeSmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Preliminaries.CommutativeAlgebra.DimensionFormula.Basic
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.Existence
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Preliminaries.HomologicalAlgebra.Abelian.GrothendieckGroup
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.ConstructionsOfSchemes.CompactOpenSuperset
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.LocallyProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleSplitting.TautologicalMap
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.Meromorphic.DenominatorRule
public import SchemeTheory.Divisors.Meromorphic.TorsionSections
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Charts
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.ProjectiveSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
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
public import SchemeTheory.Varieties.ProjectiveSpace.SmoothProjectiveVariety

/-!
# The projective bundle of a locally free module is smooth

Let `ℰ` be a finite locally free `𝒪_X`-module of constant rank `n + 1`. The projection
`π : 𝐏(ℰ) ⟶ X` of its projective bundle is smooth. Smoothness is local on the target, and over an
open on which `ℰ` is free the projection is that of `𝐏(𝒪^{n+1}) = ℙⁿ`, which is smooth by
[Stacks, Tag 0B2P].

## Main results

* `DCAG.SymGraded.smooth_freeProjectiveBundleToBase`: `𝐏(𝒪_X^{n+1})` is smooth over `X`.
* `DCAG.ProjectiveBundle.smooth_toBase`: the projection of the projective bundle of a finite
  locally free module of constant rank `n + 1` is smooth.

## References

* [Stacks Project, Tag 01OE](https://stacks.math.columbia.edu/tag/01OE)
* [Stacks Project, Tag 0B2P](https://stacks.math.columbia.edu/tag/0B2P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.SymGraded

universe u

/-- Smoothness of morphisms of schemes is local on the target. -/
theorem isZariskiLocalAtTarget_smooth :
    IsZariskiLocalAtTarget (@Smooth : MorphismProperty Scheme.{u}) :=
  HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth) (Q := RingHom.Smooth)

namespace DCAG.SymGraded

variable {X : Scheme.{u}} (n : ℕ)

/-- The projection `𝐏(𝒪_X^{n+1}) ⟶ X` of the projective bundle of a free module of rank `n + 1` is
smooth. See also [Stacks, Tag 01OE] and [Stacks, Tag 0B2P]. -/
instance smooth_freeProjectiveBundleToBase :
    Smooth (freeProjectiveBundle (X := X) n).toBase := by
  rw [← projectiveBundleIsoProjectiveSpace_hom_comp_fst (X := X) n]
  exact inferInstanceAs (Smooth
    ((projectiveBundleIsoProjectiveSpace (X := X) n).hom ≫ (projectiveSpaceOver n X ↘ X)))

end DCAG.SymGraded

namespace DCAG.ProjectiveBundle

variable {X : Scheme.{u}} (E : X.Modules) (hqc : IsQuasicoherentPieces E)

/-- The projection `𝐏(ℰ) ⟶ X` of the projective bundle of a finite locally free `𝒪_X`-module `ℰ` of
constant rank `n + 1` is smooth. See also [EGA, IV 17.3.9]. -/
theorem smooth_toBase (n : ℕ)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E (n + 1)] :
    Smooth (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase := by
  have := isZariskiLocalAtTarget_smooth.{u}
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x ↦ ?_
  obtain ⟨U, hxU, Φ, hΦ⟩ := exists_iso_morphismRestrict_free E hqc n x
  refine ⟨U, hxU, ?_⟩
  rw [(Iso.eq_inv_comp Φ).mpr hΦ]
  exact inferInstanceAs (Smooth (Φ.inv ≫ (freeProjectiveBundle (X := U.toScheme) n).toBase))

end DCAG.ProjectiveBundle
