/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/Gysin/FormRestrictionStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.DeRhamCohomology.DeRham.Complex.RelativeDifferentialForms
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorStalkUngraded
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import SchemeTheory.Divisors.EffectiveCartierWeilDivisor
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.Colimits
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotPow
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Finiteness
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.TestModuleStalk
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasiCoherent.LocallyFreeSite
public import Preliminaries.SheavesOnSpaces.StalkFiniteType.FinitePresentation
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Nakayama
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import SchemeTheory.MorphismsOfSchemes.Differentials.DifferentialMap
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPresentationExact
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import SchemeTheory.MorphismsOfSchemes.ConormalSequenceRight.Basic
public import SchemeTheory.MorphismsOfSchemes.Differentials.Stalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.DerivedCategories.CartanEilenbergResolutions.Basic
public import Mathlib.CategoryTheory.Abelian.Exact
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Filtration
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerComparison
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.DividedPowerAlgebra.Crystalline.Differentials.Connection
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.SheavesOfModules.Differentials
public import Preliminaries.SheavesOfModules.Differentials.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Morphisms.Differentials.FiniteType
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedScalarRestriction
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.PushforwardOfAnInjective
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.Homotopy
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingAugmentation
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportClosedSubset.AugmentationInvertedByDerivedFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ExactFunctorDerivedHomology
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.Injectives.GabrielPopescu
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.SheavesOfModules.Bridge.EssentialImage
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackLeftExact
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.UnboundedTriangle
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.DerivedCategories.DerivedFunctorLongExact
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
public import SchemeTheory.CohomologyOfSchemes.Cech.StandardCoverVanishing
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.PushforwardAndRestriction
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.SupportedSectionsCanonicalMaps
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialHomotopy
public import Preliminaries.MoreOnAlgebra.Cone

/-!
# The stalk of the restriction of relative differential forms to a subscheme

Let `i : Z ⟶ X` be a morphism of schemes and let `π : X ⟶ S`. The restriction of relative
differential forms `AlgebraicGeometry.Scheme.Hom.formRestriction`,

`Ω^p_{X/S} ⟶ i_*Ω^p_{Z/S}`,

is the adjoint transpose of the canonical map of [Stacks, Tag 01UV] in degree `p`. This file
identifies its stalk at a point `i z` of `X` with `KaehlerDifferential.mapExteriorPower`, the
`p`-th exterior power of the comparison of Kähler differentials of the local rings, through the
identification of the stalk of `Ω^p_{X/S}` with `⋀^p_{𝒪_{X,x}} Ω[𝒪_{X,x}⁄𝒪_{S,π x}]`.

## Main definitions

* `DCAG.RelativeDifferentialStalkMap.relativeDifferentialFormsStalkEquiv`: the stalk of
  `Ω^p_{X/S}` is the `p`-th exterior power of the stalk of `Ω_{X/S}`, Tag 01CH in degree `p`.
* `DCAG.RelativeDifferentialStalkMap.relativeDifferentialFormsStalkKaehlerEquiv`: **the stalk
  of `Ω^p_{X/S}` at `x` is `⋀^p_{𝒪_{X,x}} Ω[𝒪_{X,x}⁄𝒪_{S,π x}]`**, the previous identification
  followed by the `p`-th exterior power of
  `DCAG.RelativeDifferentialStalkMap.relativeDifferentialsStalkKaehlerEquiv`.

## Main results

* `DCAG.RelativeDifferentialStalkMap.relativeDifferentialFormsStalkKaehlerEquiv_germ`: **the
  identification on the germ of an exact wedge.** The germ at `x` of the local section
  `d b₁ ∧ ⋯ ∧ d b_p` goes to `D(germ b₁) ∧ ⋯ ∧ D(germ b_p)`. Such germs generate the stalk, so
  this formula determines the identification.

## What this does not do

Nothing here is about log poles or about effective Cartier divisors. The consumer of
`DCAG.GysinStalk.formsStalkMapEquation` is the identification of the stalk of the subsheaf
`AlgebraicGeometry.Scheme.Hom.formRestrictionKernel` of forms vanishing on a divisor with
`DCAG.LogPoles.logSubmodule`, which this file does not carry out: that needs the kernel-stalk
comparison `DCAG.SheafOfModules.TensorStalkRingedSpace.kernelStalkLinearEquiv` on top of the
square proved here.

## References

* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
* [Stacks Project, Tag 01V0](https://stacks.math.columbia.edu/tag/01V0)
* [Stacks Project, Tag 01UV](https://stacks.math.columbia.edu/tag/01UV)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme.Hom
open DCAG.RelativeDifferentialStalkMap

universe u

/-! ### The stalk of the sheaf of relative differential forms -/

namespace DCAG.RelativeDifferentialStalkMap

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X) (p : ℕ)

/-- The `𝒪_{X,x}`-module structure on the stalk at `x` of `Ω^p_{X/S}`. -/
abbrev moduleStalkRelativeDifferentialForms : Module (ToType (X.presheaf.stalk x))
    (ToType ((relativeDifferentialForms f (p : ℤ)).presheaf.stalk x)) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) (relativeDifferentialForms f (p : ℤ)).val x

/-- The `𝒪_{X,x}`-module structure on the stalk at `x` of `Ω_{X/S}`. -/
abbrev moduleStalkRelativeDifferentials : Module (ToType (X.presheaf.stalk x))
    (ToType ((relativeDifferentials f).presheaf.stalk x)) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) (relativeDifferentials f).val x

/-- **Stacks Project, Tag 01CH in degree `p` for the relative differentials of a morphism of
schemes.** The stalk at `x` of `Ω^p_{X/S}` is the `p`-th exterior power of the stalk of
`Ω_{X/S}`. -/
def relativeDifferentialFormsStalkEquiv :
    letI := moduleStalkRelativeDifferentialForms f x p
    letI := moduleStalkRelativeDifferentials f x
    ToType ((relativeDifferentialForms f (p : ℤ)).presheaf.stalk x)
      ≃ₗ[ToType (X.presheaf.stalk x)]
      ⋀[ToType (X.presheaf.stalk x)]^p
        (ToType ((relativeDifferentials f).presheaf.stalk x)) :=
  SheafOfModules.exteriorPowerStalkEquiv
    (Scheme.Modules.exteriorAlgebra (relativeDifferentials f))
    (Scheme.Modules.exteriorGenerator _)
    (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) p x

variable [DecidableEq (OrderDual (TopologicalSpace.OpenNhds x))]

/-- **The stalk at `x` of the sheaf `Ω^p_{X/S}` of relative differential `p`-forms is
`⋀^p_{𝒪_{X,x}} Ω[𝒪_{X,x}⁄𝒪_{S,f x}]`**: Tag 01CH in degree `p` followed by the `p`-th exterior
power of Tag 01V0 at `x`. -/
def relativeDifferentialFormsStalkKaehlerEquiv :
    letI := moduleStalkRelativeDifferentialForms f x p
    letI : Algebra (ToType (S.presheaf.stalk (f x))) (ToType (X.presheaf.stalk x)) :=
      (f.stalkMap x).hom.toAlgebra
    ToType ((relativeDifferentialForms f (p : ℤ)).presheaf.stalk x)
      ≃ₗ[ToType (X.presheaf.stalk x)]
      ⋀[ToType (X.presheaf.stalk x)]^p
        (KaehlerDifferential (ToType (S.presheaf.stalk (f x)))
          (ToType (X.presheaf.stalk x))) :=
  letI := moduleStalkRelativeDifferentialForms f x p
  letI := moduleStalkRelativeDifferentials f x
  letI : Algebra (ToType (S.presheaf.stalk (f x))) (ToType (X.presheaf.stalk x)) :=
    (f.stalkMap x).hom.toAlgebra
  (relativeDifferentialFormsStalkEquiv f x p).trans
    (Koszul.exteriorPowerLinearEquiv p (relativeDifferentialsStalkKaehlerEquiv f x))

/-- **The identification of the stalk of `Ω^p_{X/S}` on the germ of an exact wedge.** The germ at
`x` of the local section `d b₁ ∧ ⋯ ∧ d b_p` of `Ω^p_{X/S}` goes to the wedge
`D(germ b₁) ∧ ⋯ ∧ D(germ b_p)` of the universal `𝒪_{S,f x}`-differentials of the germs.

Such wedges span `⋀^p_{𝒪_{X,x}} Ω[𝒪_{X,x}⁄𝒪_{S,f x}]`, so this formula determines the
identification. -/
theorem relativeDifferentialFormsStalkKaehlerEquiv_germ (U : X.Opens) (hx : x ∈ U)
    (b : Fin p → Γ(X, U)) :
    letI := moduleStalkRelativeDifferentialForms f x p
    letI : Algebra (ToType (S.presheaf.stalk (f x))) (ToType (X.presheaf.stalk x)) :=
      (f.stalkMap x).hom.toAlgebra
    relativeDifferentialFormsStalkKaehlerEquiv f x p (TopCat.Presheaf.germ
        (relativeDifferentialForms f (p : ℤ)).val.presheaf U x hx
        ((relativeDifferentialFormsAlgebra f).toPresheafGradedAlgebra.homogeneousProd (op U) p
          fun j => (Scheme.Modules.exteriorGenerator (relativeDifferentials f)).val.app (op U)
            ((universalRelativeDerivation f).d (b j)))) =
      exteriorPower.ιMulti (ToType (X.presheaf.stalk x)) p
        fun j => KaehlerDifferential.D (ToType (S.presheaf.stalk (f x)))
          (ToType (X.presheaf.stalk x)) ((X.presheaf.germ U x hx).hom (b j)) := by
  let := moduleStalkRelativeDifferentialForms f x p
  let := moduleStalkRelativeDifferentials f x
  let : Algebra (ToType (S.presheaf.stalk (f x))) (ToType (X.presheaf.stalk x)) :=
    (f.stalkMap x).hom.toAlgebra
  refine Eq.trans (congrArg
    (Koszul.exteriorPowerLinearEquiv p (relativeDifferentialsStalkKaehlerEquiv f x))
    (SheafOfModules.exteriorPowerStalkEquiv_germ_homogeneousProd
      (Scheme.Modules.exteriorAlgebra (relativeDifferentials f))
      (Scheme.Modules.exteriorGenerator _)
      (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) p x U hx
      (fun j => (universalRelativeDerivation f).d (b j)))) ?_
  refine Eq.trans (exteriorPower.map_apply_ιMulti _ _) ?_
  refine congrArg _ (funext fun j => ?_)
  exact relativeDifferentialsStalkKaehlerEquiv_germ_d f x
    (OrderDual.toDual (⟨U, hx⟩ : TopologicalSpace.OpenNhds x)) (b j)

/-- **Finitely many germs at a point come from one open neighbourhood.** -/
theorem exists_germ_eq_of_fin {Y : Scheme.{u}} (y : Y) {n : ℕ}
    (c : Fin n → ToType (Y.presheaf.stalk y)) :
    ∃ (U : Y.Opens) (hy : y ∈ U) (b : Fin n → Γ(Y, U)),
      ∀ j, (Y.presheaf.germ U y hy).hom (b j) = c j := by
  choose W hW t ht using fun j : Fin n => Y.presheaf.exists_germ_eq (c j)
  have hy : y ∈ (⨅ j, W j : TopologicalSpace.Opens Y) := by
    have h : y ∈ (↑(⨅ j, W j) : Set Y) := by
      rw [TopologicalSpace.Opens.coe_iInf]; exact Set.mem_iInter.2 hW
    exact h
  refine ⟨⨅ j, W j, hy,
    fun j => (Y.presheaf.map (homOfLE (iInf_le W j)).op).hom (t j), fun j => ?_⟩
  exact Eq.trans (Y.presheaf.germ_res_apply (homOfLE (iInf_le W j)) y _ (t j)) (ht j)

end DCAG.RelativeDifferentialStalkMap

end
