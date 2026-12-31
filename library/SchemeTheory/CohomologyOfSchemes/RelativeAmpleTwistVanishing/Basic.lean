/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeAmpleTwistVanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RestrictionOnSchemes
public import Preliminaries.CohomologyOfSheaves.Leray.AbelianSheafSpectralSequence
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.RightDerivedCoEdge
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.UniformVanishing
public import SchemeTheory.CohomologyOfSchemes.UniformVanishing.Basic
public import SchemeTheory.LimitsOfSchemes.ProperQcoh.Basic
public import SchemeTheory.LimitsOfSchemes.VanishingLocal
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleAffineBase.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleGlobalGeneration.Twist

/-!
# Twists by powers of an invertible module

Let `ℱ` be a module on a scheme `X` and `ℒ` an invertible module.  The twists `ℱ ⊗ ℒ^{⊗ n}` commute
with restriction to opens, and are quasi-coherent for coherent `ℱ`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeAmpleTwistVanishing.restrictTensorPowTwistIso`: the restriction of
  a twist.

## Main results

* `DCAG.AlgebraicGeometry.RelativeAmpleTwistVanishing.isQuasicoherent_tensorPowTwist`: twists of
  coherent modules are quasi-coherent.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01CD, 01CE, 01CU
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Ample DCAG.RelativeVeryAmple RingedSpaceModuleAdjunction

universe u

namespace DCAG.AlgebraicGeometry.RelativeAmpleTwistVanishing

attribute [local instance] HasDerivedCategory.standard

/-! ### Restriction of a twist to an open -/

/-- The isomorphism `(ℱ ⊗ ℒ^{⊗ n})|_U ≅ ℱ|_U ⊗ (ℒ|_U)^{⊗ n}` for an open `U`. -/
noncomputable def restrictTensorPowTwistIso {X : Scheme.{u}} (U : X.Opens) (F L : X.Modules)
    [IsInvertibleModule X L] (n : ℕ) :
    (Scheme.Modules.restrictFunctor U.ι).obj
          (tensorModules X F (tensorPowModule X L (n : ℤ))) ≅
        tensorModules U.toScheme ((Scheme.Modules.restrictFunctor U.ι).obj F)
          (tensorPowModule U.toScheme
            ((modulePullback U.ι.toLRSHom.toShHom).obj L) (n : ℤ)) :=
  (Scheme.Modules.restrictFunctorIsoPullback U.ι).app
        (tensorModules X F (tensorPowModule X L (n : ℤ))) ≪≫
      pullbackTensorModulesIso U.ι F (tensorPowModule X L (n : ℤ)) ≪≫
    tensorModulesMapIso U.toScheme
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F).symm)
      (pullbackTensorPowModuleIso U.ι L n)

/-! ### Quasi-coherence of a twist -/

/-- The twists of a coherent module by the powers of an invertible module are quasi-coherent. -/
theorem isQuasicoherent_tensorPowTwist {X : Scheme.{u}} (F L : X.Modules) [F.IsCoherent]
    [IsInvertibleModule X L] (n : ℤ) :
    (tensorModules X F (tensorPowModule X L n)).IsQuasicoherent :=
  @AlgebraicGeometry.tensorSheaf_isQuasicoherent X.toRingedSpace _ _
    (_root_.SheafOfModules.isQuasicoherent_of_isCoherent F)
    (DCAG.AmpleGlobalGeneration.isQuasicoherent_tensorPowModule L n)


end DCAG.AlgebraicGeometry.RelativeAmpleTwistVanishing
