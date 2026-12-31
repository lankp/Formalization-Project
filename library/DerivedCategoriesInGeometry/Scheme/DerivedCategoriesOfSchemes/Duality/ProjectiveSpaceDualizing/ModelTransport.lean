/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectiveSpaceDualizing/ModelTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DerivedQCoh.AffineOpensChaoticQuasicoherentEquality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProjectiveSpaceDualizing.PushforwardTwists
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback
public import Preliminaries.Categories.Adjunction.AdjunctionUnit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.UnitComparison
public import Preliminaries.SheavesOfModules.SheafInternalHom.Basic
public import Preliminaries.SheavesOfModules.TensorPowers.Basic
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsRingIso
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingModule
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QcqsRightAdjoint
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherent.WeakSerre.DerivedComparison
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersion
public import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.AffineBaseSectionsNatIndexed
public import SchemeTheory.Schemes.ModuleGlobalSections
public import SchemeTheory.Schemes.QuasiCoherent.AffineIsoCriterion
public import SchemeTheory.CohomologyOfSchemes.CoefficientScalars
public import SchemeTheory.CohomologyOfSchemes.SerreFiniteness
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Twist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.TopDegreeVanishing
public import Preliminaries.CommutativeAlgebra.MvPolynomial.HomogeneousBasis
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartQcoh
public import Preliminaries.DerivedCategories.Generators

/-!
# Carrying the twists of the `Proj` model of projective space to `ℙⁿ_S`

Over an affine base `S` with ring of global functions `A = Γ(S, ⊤)`, projective space has two
models in this library: the homogeneous spectrum `P = Proj A[T₀, …, Tₙ]`, on which the generator
`𝒪 ⊕ 𝒪(-1) ⊕ ⋯ ⊕ 𝒪(-n)` of [Stacks, Tag 0A9V] is stated, and the base change `X = ℙⁿ_S`, on
which the dualizing complex of [Stacks, Tag 0A9W] is computed. They are identified by the
isomorphism `DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.projCompare`, which carries
the twists to the twists. This file transports along it:

* derived direct image along an isomorphism of schemes is an equivalence
  `D_QCoh(𝒪_P) ≌ D_QCoh(𝒪_X)`, compatible with the shift;
* along an affine morphism it carries a quasi-coherent module placed in a single degree to its
  direct image placed in the same degree;
* so the equivalence carries `⨁_{0 ≤ k ≤ n} 𝒪_P(-k)` to the object
  `DCAG.Duality.ProjectiveSpaceDualizing.twistGenerator` of `D_QCoh(𝒪_X)`;
* and a weak generator of a triangulated category is carried by an equivalence commuting with the
  shift to a weak generator.

## Main results

* `DCAG.Duality.ProjectiveSpaceDualizing.derivedPushforwardSingleIsoOfIsAffineHom`:
  `Rf_*(ℱ[a]) ≅ (f_*ℱ)[a]` for `f` affine and `ℱ` quasi-coherent.

## References

* [Stacks Project, Tag 09SJ](https://stacks.math.columbia.edu/tag/09SJ)
* [Stacks Project, Tag 0A9V](https://stacks.math.columbia.edu/tag/0A9V)
* [Stacks Project, Tag 0A9W](https://stacks.math.columbia.edu/tag/0A9W)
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
