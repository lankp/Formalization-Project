/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectiveSpaceDualizing/ModelTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DerivedQCoh.AffineOpensChaoticQuasicoherentEquality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProjectiveSpaceDualizing.PushforwardTwists
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.UnitComparison
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersion
public import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples
public import SchemeTheory.Schemes.QuasiCoherent.AffineIsoCriterion
public import SchemeTheory.CohomologyOfSchemes.CoefficientScalars

/-!
# The derived direct image of a shifted quasi-coherent module along an affine morphism

## Main definitions

* `DCAG.Duality.ProjectiveSpaceDualizing.derivedPushforwardSingleIsoOfIsAffineHom`: `Rf_*(ℱ[a]) ≅
  (f_*ℱ)[a]` for an affine morphism `f` and a quasi-coherent module `ℱ`.

## References

* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

universe w u

namespace DCAG.Duality.ProjectiveSpaceDualizing

/-! ### Derived direct image along an affine morphism and along an isomorphism -/

/-- **`Rf_*(ℱ[a]) ≅ (f_*ℱ)[a]` for an affine morphism `f` and a quasi-coherent module `ℱ`**: the
higher direct images of `ℱ` vanish ([Stacks, Tag 01XC]), so `Rf_*(ℱ[a])` has cohomology only in
degree `a`, where it is `R⁰f_*ℱ = f_*ℱ`. -/
def derivedPushforwardSingleIsoOfIsAffineHom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules] (F : X.Modules)
    [F.IsQuasicoherent] (a : ℤ) :
    (derivedPushforward f).obj ((DerivedCategory.singleFunctor _ a).obj F) ≅
      (DerivedCategory.singleFunctor Y.Modules a).obj ((Scheme.Modules.pushforward f).obj F) :=
  isoSingleOfConcentrated _ a _
    (fun q hq => isZero_homology_derivedPushforward_single f F a q fun k hk =>
      DCAG.AffineHigherDirectImage.isZero_rightDerived_pushforward f F k (by omega))
    ((DCAG.Duality.DerivedPushforward.singleCompDerivedPushforwardHomologyIso f a a 0
        (by simp)).app F ≪≫
      (DCAG.AlgebraicGeometry.DerivedPushforward.pushforwardRightDerivedZeroIso f).app F)

end DCAG.Duality.ProjectiveSpaceDualizing

end
