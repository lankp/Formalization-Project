/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleConormal/CanonicalMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CommutativeAlgebra.Blowup.Basic
public import Preliminaries.CommutativeAlgebra.Blowup.Defs
public import Preliminaries.CommutativeAlgebra.Blowup.ReesGrading
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Localization
public import Preliminaries.CommutativeAlgebra.DirectSum.ExternalGrading
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.FinitelyGenerated
public import Preliminaries.CommutativeAlgebra.GradedSections.Avoidance
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.AwayFlatOverBase
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.Construction
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.ProductOfDomains
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.DegreeOne
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.DimensionTwoOpens
public import Preliminaries.CommutativeAlgebra.SymmetricPower.BaseChange
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.RelativeProjTwists.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationUnitSections
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.MoreOnAlgebra.Locality
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.MoreOnAlgebra.RegularIdealSheaf.Algebra
public import Preliminaries.MoreOnAlgebra.RegularImmersion.Sequence
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.AffineSymmetricAlgebra.BaseChange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.GoodOpenClose.Restrict
public import Preliminaries.SheavesOfModules.InvertibleRankOneIff.Basic
public import Preliminaries.SheavesOfModules.NonvanishingPullback.Algebra
public import Preliminaries.SheavesOfModules.NonvanishingPullback.StalkBridge
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SheavesOfModules.PicardBaseChange.InversePairing
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Preliminaries.SheavesOfModules.SectionRingGeometric.GlobalSections
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.SheavesOfModules.SheafInternalHom.Basic
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import Preliminaries.SheavesOnSpaces.ChartTransNonNested.Glue
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Abelian
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.ModuleBilinearGlue.Basic
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import Preliminaries.SheavesOnSpaces.RingedSpace.PrecedingIdealSections
public import Preliminaries.SheavesOnSpaces.SchemeModuleGlue.Chart
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Preliminaries.SitesAndSheaves.SymAlgebraQcohPieces.Restrict
public import SchemeTheory.Divisors.InvertibleQuotient.Basic
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated

/-!
# The invertible module of an invertible quotient

## Main results

* `DCAG.ProjectiveBundleConormal.isInvertible_quotient`: the module `Q.L` of an invertible quotient
  is invertible in the sense of `DCAG.SheafOfModules.IsInvertible`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open RingedSpaceModuleAdjunction
open DCAG.SheafInternalHom (isSheaf_structureRingPresheaf)

universe u

namespace DCAG.ProjectiveBundleConormal

/-- The monoidal structure on the sheaves of modules of a scheme whose tensor product is
`DCAG.SheafOfModules.Tensor.sheafTensor` and whose unit is the structure sheaf, both definitionally.
It is local, since `AlgebraicGeometry.Scheme.Modules` carries more than one. -/
@[instance_reducible] local instance monoidalSheafTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  _root_.SheafOfModules.monoidalCategorySheafTensor X.toRingedSpace.sheaf

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]

/-! ### The twisted tautological map on the kernel of an invertible quotient -/

variable (Q : DCAG.Divisors.InvertibleQuotient X E)

/-- The module `Q.L` of an invertible quotient is invertible in the sense of
`DCAG.SheafOfModules.IsInvertible`. -/
instance isInvertible_quotient :
    DCAG.SheafOfModules.IsInvertible X.presheaf (isSheaf_structureRingPresheaf X) Q.L :=
  Q.invertible

end DCAG.ProjectiveBundleConormal

end
