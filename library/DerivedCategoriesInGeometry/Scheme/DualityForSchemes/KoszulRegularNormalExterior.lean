/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulRegularNormalExterior.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.AlgebraicGeometry.Birational.Dominant
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Tactic
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CommutativeAlgebra.Blowup.Affine
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalk
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import Preliminaries.SheavesOfModules.Differential
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.EvaluationZero
public import Preliminaries.SheavesOfModules.FreeBasis
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.FiniteLocallyFree
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.RegularImmersion
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.ConormalLocallyFree
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.Implications
public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MorphismsOfSchemes.Affine.MorphismRestrictAppTop
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.QuasicoherentPushforward
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericResidueField
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.Conormal.AffineCoborder
public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantRank
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.BaseChange
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.Schemes.Immersion.ClosedSubspaceScheme
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.Varieties.Defs.Fibre
public import SchemeTheory.Varieties.NoetherianDimensionOne.GloballyGenerated

/-!
# The object `⋀^r 𝒩 [-r]` of a Koszul-regular closed immersion

Let `i : X ⟶ Y` be a Koszul-regular closed immersion of schemes with normal sheaf
`𝒩 = 𝓗om_{𝒪_X}(𝒞_{X/Y}, 𝒪_X)`. Its rank `r` is a locally constant function on `X`. The object
`⋀^r 𝒩 [-r]` of [Stacks, Tag 0BR0] is the complex with zero differential whose degree-`n` term is
`⋀ⁿ𝒩` on the open and closed locus `r = n`, extended by zero.

## Main definitions

* `DCAG.Duality.KoszulRegular.normalRank`: the rank `r`.
* `DCAG.Duality.KoszulRegular.normalRankLocus`: the locus where `r = n`, for `n : ℤ`.
* `DCAG.Duality.KoszulRegular.normalExteriorTerm`: `⋀ⁿ𝒩` on this locus, extended by zero.
* `DCAG.Duality.KoszulRegular.normalExteriorComplex`: the complex `⋀^r 𝒩 [-r]`.

## Main results

* `DCAG.Duality.KoszulRegular.isFiniteLocallyFree_normalSheaf`: the normal sheaf of a Koszul-regular
  immersion is finite locally free.

## References

* [Stacks Project, Tag 0BR0](https://stacks.math.columbia.edu/tag/0BR0)
* [Stacks Project, Tag 01R1](https://stacks.math.columbia.edu/tag/01R1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace ExtensionByZeroModules

universe u

namespace DCAG.Duality.KoszulRegular

open DCAG.AlgebraicGeometry.RegularIdealSheaf

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsImmersion i]

/-- The normal sheaf of a Koszul-regular immersion is finite locally free. -/
theorem isFiniteLocallyFree_normalSheaf (hi : IsKoszulRegularImmersion i) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (R := X.ringCatSheaf) (DCAG.Divisors.normalSheaf i) :=
  DCAG.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf _
    (isFiniteLocallyFree_conormalSheaf_of_isQuasiRegularImmersion i
      (isQuasiRegularImmersion_of_isH1RegularImmersion i
        (isH1RegularImmersion_of_isKoszulRegularImmersion i hi)))

/-- The rank `r` of the normal sheaf of a Koszul-regular immersion, as a locally constant
function `X → ℕ`. -/
def normalRank (hi : IsKoszulRegularImmersion i) : LocallyConstant X ℕ :=
  @DCAG.Chow.moduleRank X (DCAG.Divisors.normalSheaf i) (isFiniteLocallyFree_normalSheaf i hi)

/-- The locus `X_n` where the normal sheaf has rank `n`, an open subset of `X` (it is also
closed, being a fiber of a locally constant function). For `n < 0` it is empty. -/
def normalRankLocus (hi : IsKoszulRegularImmersion i) (n : ℤ) : X.Opens :=
  ⟨{x | ((normalRank i hi x : ℕ) : ℤ) = n},
    ((normalRank i hi).isLocallyConstant.comp (fun m : ℕ ↦ (m : ℤ))).isOpen_fiber n⟩

/-- A point `x` lies in `normalRankLocus i hi n` if and only if the rank of the normal sheaf at
`x` is `n`. -/
theorem mem_normalRankLocus (hi : IsKoszulRegularImmersion i) {n : ℤ} {x : X} :
    x ∈ normalRankLocus i hi n ↔ ((normalRank i hi x : ℕ) : ℤ) = n :=
  Iff.rfl

/-- The degree-`n` term of `⋀^r 𝒩 [-r]`: the `n`-th exterior power of the normal sheaf over
`𝒪_X`, restricted to the locus `X_n` where the rank is `n` and extended by zero. -/
def normalExteriorTerm (hi : IsKoszulRegularImmersion i) (n : ℤ) :
    SheafOfModules.{u} (structureSheaf X.toRingedSpace.sheaf) :=
  (jShriek (normalRankLocus i hi n) (structureSheaf X.toRingedSpace.sheaf)).obj
    ((jStar (normalRankLocus i hi n) (structureSheaf X.toRingedSpace.sheaf)).obj
      (Scheme.Modules.exteriorPower (DCAG.Divisors.normalSheaf i) n))

/-- The complex `⋀^r 𝒩 [-r]`, with zero differential: its degree-`n` term is `⋀ⁿ𝒩` on the
locus where the rank `r` of `𝒩` is `n`, extended by zero. On each such locus it is `⋀ⁿ𝒩[-n]`. -/
def normalExteriorComplex (hi : IsKoszulRegularImmersion i) :
    CochainComplex (SheafOfModules.{u} (structureSheaf X.toRingedSpace.sheaf)) ℤ :=
  CochainComplex.zeroDifferentialComplex (normalExteriorTerm i hi)

end DCAG.Duality.KoszulRegular
