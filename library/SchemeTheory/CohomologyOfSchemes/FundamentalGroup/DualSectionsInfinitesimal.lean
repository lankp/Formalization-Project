/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FundamentalGroup/DualSectionsInfinitesimal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import SchemeTheory.ChowHomologyAndChernClasses.BivariantLemmas.DualBaseChangeCompatibility
public import SchemeTheory.ChowHomologyAndChernClasses.BivariantLemmas.VirtualNormalBundleBaseChange
public import SchemeTheory.Schemes.TopoiBridge.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.UniversalProperty
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.QuasiAffineAndImmersion
public import SchemeTheory.Descent.FpqcAffine
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcLocalAtTarget
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffine
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite
public import Mathlib.AlgebraicGeometry.Sites.Representability
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.AlgebraicGeometry.Sites.SheafQuasiCompact
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.TopologiesOnSchemes.FpqcOverSiteDichotomy
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Jacobson.Ideal
public import SchemeTheory.PropertiesOfSchemes.AlgebraSheafModuleFunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFullyFaithful.SectionsComplete
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomVariance
public import Preliminaries.SheavesOfModules.ProperMapping.CoherenceClosure
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.AffineSections
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.Adjunction
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.PushforwardCoherent
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.StalkTensorRing
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.MoreOnFlatness.Etale.LiftAcrossClosedImmersion
public import Mathlib.AlgebraicGeometry.Cover.Directed
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Affine.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import SchemeTheory.Varieties.Defs.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.LimitsOfSchemes.CutOut
public import SchemeTheory.LimitsOfSchemes.LimitApproxFunctor.Glue
public import SchemeTheory.Schemes.NoetherianApproximation.GluePair
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Filtration
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Quotient
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualFiniteLocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.ModulesOnSites.Sheaf.FreeTensorFree
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Equivalence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Stacks.Sites.Stack.InheritedSite
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Logic.Small.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.SliceScalarRestriction
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import SchemeTheory.CohomologyOfSchemes.InternalHomCoherent.AffineSections
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Module maps into the structure sheaf, and the infinitesimal neighbourhoods

Let `κ : Z' ⟶ Z` be a closed immersion and `N` a finite locally free `𝒪_Z`-module. The morphisms
`N ⟶ 𝒪_Z` are the global sections of the dual `N^∨`, and the morphisms
`N ⟶ (ι_n) _* 𝒪_{Z'_n}` into the direct image from the `n`-th infinitesimal neighbourhood are the
sections of `N^∨` over that neighbourhood, because the dual base-change map
`ι_n^*(N^∨) ⟶ (ι_n^* N)^∨` of [Stacks, Tag 0GMX] is invertible for a finite locally free module.
This file builds those two identifications and shows that they carry the canonical maps between
the sections to composition with the canonical maps of direct image algebras.

## Main definitions

* `DCAG.FundamentalGroup.pullbackDualSheafIso` — the dual base-change isomorphism
  `g^*(N^∨) ≅ (g^* N)^∨` of a finite locally free module, at Mathlib's pullback spelling.

## Implementation notes

The dual base-change map is stated in the ringed-space spelling
`RingedSpaceModuleAdjunction.modulePullback g.toLRSHom.toShHom`, which is definitionally
`AlgebraicGeometry.Scheme.Modules.pullback g` but is not interchangeable with it to the
elaborator; `DCAG.ToposBridge.scheme_modules_pullback_eq` and
`DCAG.ModuleSkyscraper.pullbackPushforwardAdjunction_eq_modulePullbackPushforwardAdjunction`
are the named transports.

The unit square and the transition square are proved on components, and the components are taken
on `N` rather than on its pullback: a morphism `N ⟶ (ι_n) _* 𝒪_{Z'_n}` is, by
`CategoryTheory.Adjunction.homEquiv_unit`, determined by its values on the canonical images of
local sections of `N`, and on exactly those images the dual base-change map is computed by
`DCAG.Chow.pullbackDualMap_eval` together with `DCAG.Chow.pullbackEvaluation_unit_tmul`.
Taking the components on the pullback instead would need the much more expensive statement that
two morphisms out of `ι_n^* N` agreeing on canonical images agree.

In the transition square the section fed to the dual base-change map of the structure morphism of
the source is *not* a canonical image — it is the canonical map on sections applied to an
arbitrary section — so `DCAG.FundamentalGroup.pullbackDualSheafIso_unit_apply` does not reach
it. `DCAG.Chow.pullbackDualMap_comp` does: it is an identity of morphisms, hence holds of every
local section, and it factors the dual base-change map of the composite through the dual
base-change maps of the two factors, after which the section *is* a canonical image for the
second factor. The identification of the structure morphism of the source with that composite is
made by substituting it away, which is why the statement takes the identification as a hypothesis
rather than reading it off a morphism in the slice category.

The transition maps are given for an arbitrary `n ≤ m` rather than only for successors, because
that is the indexing of the compatible families of
`DCAG.Algebraization.IsInfinitesimalSectionsComplete`, while
`DCAG.FundamentalGroup.nthOrderTransitionMap` is the successor case alone.

## References

* [Stacks Project, Tag 0GN2](https://stacks.math.columbia.edu/tag/0GN2)
* [Stacks Project, Tag 0GMX](https://stacks.math.columbia.edu/tag/0GMX)
* [Stacks Project, Tag 0882](https://stacks.math.columbia.edu/tag/0882)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open DCAG.AlgebraicGeometry.ReflexiveModules (dualSheaf dualPairing dualMap
  dualPairing_terminal dualMap_id)

open DCAG.RelativeSpec DCAG.Thickenings
open scoped AlgebraicGeometry

universe u

namespace DCAG.FundamentalGroup

attribute [local instance] CategoryTheory.Abelian.toPreadditive

/-! ### The dual base-change isomorphism at Mathlib's pullback -/

/-- **The dual base-change map of a finite locally free module is invertible**,
`g^*(N^∨) ≅ (g^* N)^∨`, written at `AlgebraicGeometry.Scheme.Modules.pullback`. -/
@[ega "0 5.4.5" "special case", ega "IV 18.5.1" "partial"]
public def pullbackDualSheafIso {X Y : Scheme.{u}} (g : Y ⟶ X) (N : X.Modules)
    (hN : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} N) :
    (Scheme.Modules.pullback g).obj (dualSheaf N) ≅
      dualSheaf ((Scheme.Modules.pullback g).obj N) :=
  @asIso _ _ _ _ (DCAG.Chow.pullbackDualMap g N) (DCAG.Chow.pullbackDualMap_isIso g N hN)

/-- The dual base-change map, evaluated on the canonical image of a local functional, is the
pullback of the function that functional computes. -/
public theorem pullbackDualSheafIso_unit_apply {X Y : Scheme.{u}} (g : Y ⟶ X) (N : X.Modules)
    (hN : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} N) (U : X.Opens)
    (s : (dualSheaf N).val.obj (op U)) (m : N.val.obj (op U)) :
    (((pullbackDualSheafIso g N hN).hom.val.app (op (g ⁻¹ᵁ U))
            (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
              (dualSheaf N)).val.app (op U) s)).app
          (op (Over.mk (𝟙 (g ⁻¹ᵁ U))))).hom
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (op U) m) =
      (g.app U).hom ((s.app (op (Over.mk (𝟙 U)))).hom m) :=
  (DCAG.Chow.pullbackDualMap_eval g N (g ⁻¹ᵁ U) _ _).trans
    (DCAG.Chow.pullbackEvaluation_unit_tmul g N U s m)

end DCAG.FundamentalGroup

end
