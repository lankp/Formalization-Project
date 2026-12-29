/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/DerivedRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.CoconeOfRingCocone
public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.FilteredColimits
public import Preliminaries.CommutativeAlgebra.Module.FinitePresentation.Factorization
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.Basic
public import SchemeTheory.TopologiesOnSchemes.BigSites.StandardCoveringSieves
public import Preliminaries.CommutativeAlgebra.SymmetricPower.Presentation
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Sites.Over
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.EtaleCohomology.Topologies.StandardCoverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Zariski.BigSite
public import SchemeTheory.TopologiesOnSchemes.ZariskiTopology.Sites
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import Mathlib.AlgebraicGeometry.Sites.Pretopology
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import SchemeTheory.TopologiesOnSchemes.ExtendingFunctorsSheaf.OpenSubobjects
public import SchemeTheory.EtaleCohomology.Topologies.StandardRefinement
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeClosedInFinitePresentation.Basic
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import SchemeTheory.TopologiesOnSchemes.Vtopology.CoveringExistence
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.AffineScheme
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Unramified.LocalStructure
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
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Topology.Dimension.CounterexampleCodimension
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import SchemeTheory.TopologiesOnSchemes.Syntomic.StandardRefinement
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import SchemeTheory.EtaleCohomology.Descent.Module.AmitsurAcyclic
public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Mathlib.CategoryTheory.Sites.Coherent.RegularSheaves
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.Hypercover.SheafOfTypes
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Topologies.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Preliminaries.SitesAndSheaves.Pretopology.CombinatorialEquivalence
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
public import SchemeTheory.TopologiesOnSchemes.Ph.ChowConsumption
public import SchemeTheory.MorphismsOfSchemes.ProperCoproduct
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.LimitsOfSchemes.ChowQcqs.Basic
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.Schemes.Valuative.Specialization
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import SchemeTheory.LimitsOfSchemes.ProperFinitePresentationLimit
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import Preliminaries.CohomologyOnSites.Cech.VanishingOnCofinalCoverings
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties
public import Preliminaries.SetTheory.EssentiallySmall
public import Preliminaries.SetTheory.FiniteType
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import SchemeTheory.Descent.Topologies.StandardCoveringDisjointUnion
public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongAFunctor
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.SheafQuasiCompact
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.Comparison
public import SchemeTheory.TopologiesOnSchemes.Spaces.Coproduct
public import SchemeTheory.TopologiesOnSchemes.StandardCoveringSingletonReduction
public import Preliminaries.SitesAndSheaves.DisjointCoverSections
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Preliminaries.CohomologyOnSites.Cech.ComplexOfAFamily
public import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.BigSites.AbelianSheaves
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.BigSiteObjectCohomology
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import Mathlib.CategoryTheory.Limits.IsConnected
public import SchemeTheory.TopologiesOnSchemes.BigSites.CoveringRefinesSieve
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Support.SyntomicSiteRepresentatives
public import SchemeTheory.TopologiesOnSchemes.SyntomicTopology.Coverings
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismComp
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import SchemeTheory.TopologiesOnSchemes.AffineRefinement
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiLimits
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import SchemeTheory.TopologiesOnSchemes.Etale.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.CohomologyOnSites.Cech.ComplexOfASingletonUpToIso
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Basic
public import Preliminaries.Injectives.Preadditive.Injective.GrothendieckFunctorial
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.Flat.CategoryTheory
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.SectionsEpi
public import SchemeTheory.Descent.Topologies.AssociatedModuleOnSite
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleBaseChangeNaturality
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.TopologiesOnSchemes.FpqcOverSiteDichotomy
public import SchemeTheory.EtaleCohomology.CechComparison.AssociatedModuleOnCoarserTopologies
public import SchemeTheory.TopologiesOnSchemes.BigSites.OverSliceContinuity
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import SchemeTheory.EtaleCohomology.EtaleZariskiCohomology
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.Schemes.TorsionQuasicoherent.Local
public import SchemeTheory.Descent.SectionsPullbackComparison.Comparison
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.SheavesOfModules.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits
public import SchemeTheory.Descent.BaseSites
public import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet
public import Mathlib.Algebra.Category.Grp.Abelian
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import SchemeTheory.TopologiesOnSchemes.Adequate.AdequateModules.AffineSectionsFullyFaithful
public import SchemeTheory.TopologiesOnSchemes.CartesianModulesOnAffineSite
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.WeakSerreAcrossTopologies
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherent.WeakSerre.DerivedComparison

/-!
# Restricting a derived adjunction to the adequate and quasi-coherent subcategories

Let `S` be a scheme and let `B` be a chosen big `τ`-site over `S`. The morphism of ringed sites
`f : ((Sch/S)_τ, 𝒪) ⟶ (S_Zar, 𝒪_S)` of [Stacks, Tag 070U] is expected to induce adjoint functors
between `D_Adeq(𝒪)`, the complexes of `𝒪`-modules on the big site with adequate cohomology, and
`D_QCoh(S)`, the complexes of `𝒪_S`-modules with quasi-coherent cohomology, with
`Rf_* Lf^* ≅ id`. This is [Stacks, Tag 070W].

This file supplies the subcategory bookkeeping that statement needs, in the two forms the source
uses it.

*The pushforward side.* The source's argument for `Rf_* : D_Adeq(𝒪) ⟶ D_QCoh(S)` is that after
the reduction to the Zariski topology of [Stacks, Tag 070V] the functor `f_*` is restriction to a
subcategory, hence exact, so `Rf_* = f_*`; the landing is then the module-level statement that
the restriction of an adequate module is quasi-coherent, which is [Stacks, Tag 06VM] (1). On a
chosen big fppf site over `S` both ingredients are in the library: the functor is
`DCAG.Adequate.BigSite.restrictModuleOfSheaf`, the direct image of sheaves of modules along the
morphism of ringed sites of [Stacks, Tag 070U], and the module-level landing is
`DCAG.Adequate.BigSite.isQuasicoherent_zariskiRestrictModule`. The step from the module-level
landing to the derived one is `DerivedCategoryB.mapDerivedCategoryB` below: an *exact* functor
commutes with the cohomology functors of the unbounded derived category, so it carries `D_B` into
`D_B'` as soon as it carries `B` into `B'`.

*The adjunction side.* Once both landings are available, the adjunction and the isomorphism
`Rf_* Lf^* ≅ id` are the ambient derived adjunction and the invertibility of its unit, read
through the two fully faithful inclusions. That reading is
`DerivedCategoryB.restrictAdjunction` and `DerivedCategoryB.restrictAdjunctionUnitIso`.

## Main definitions

* `DerivedCategoryB.mapDerivedCategoryHomologyIso` — an exact additive functor commutes with the
  cohomology functors of the unbounded derived category.

## Implementation notes

**What is assumed and why.** On the adjunction side neither the ambient derived adjunction for
the morphism of [Stacks, Tag 070U] nor the landing of `Lf^*` is constructed here; they are the
hypotheses `adj`, `hL` and `hR`, and the clause strings of those tagged declarations say so.

The ambient adjunction is not available in the library for *this* morphism. The unbounded derived
pullback–pushforward adjunction of [Stacks, Tag 07A6] is
`DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.derivedPullbackPushforwardAdjunction`,
and it is stated for morphisms of ringed topoi whose site has its objects and its morphisms in
one and the same universe. The source of the morphism of [Stacks, Tag 070U],
`AlgebraicGeometry.BigFppfOver.baseRingedTopos`, is a site whose objects are one universe above
its morphisms, so that adjunction does not apply to
`AlgebraicGeometry.BigFppfOver.baseToZariskiRingedToposHom` as it stands. Carrying the ambient
adjunction as a hypothesis keeps the subcategory statements usable at whatever construction of
`Lf^*` and `Rf_*` for this morphism lands later.

On the pushforward side the only thing left open is right exactness of the restriction functor.
Its additivity and its preservation of finite limits hold with no hypothesis — on underlying
presheaves the direct image is restriction along `v.op`, and it is a right adjoint — and are
recorded as the instances `DCAG.Adequate.BigSite.additive_restrictModuleOfSheaf` and
`DCAG.Adequate.BigSite.preservesFiniteLimits_restrictModuleOfSheaf`. Preservation of finite
colimits is the content of the source's reduction to the Zariski topology: the direct image along
an inclusion of sites is exact when the inclusion is almost cocontinuous ([Stacks, Tag 04BD],
available as
`DCAG.SheafOfModules.PushforwardRightExact.exactFunctor_pushforward_of_isAlmostCocontinuous`),
and the inclusion of the small Zariski site is almost cocontinuous into the big *Zariski* site
but not into the finer ones. The library carries almost cocontinuity of the analogous inclusion
for the Zariski site of a locally quasi-compact space
(`DCAG.Topology.LocallyQuasiCompactZariskiSituation.opensToSlice_isAlmostCocontinuous`) and not
for a chosen big site of schemes, so right exactness is an instance argument on the concrete
restriction functor.

*Which form of [Stacks, Tag 06VM] (1) is used.* The module-level landing is
`DCAG.Adequate.BigSite.isQuasicoherent_zariskiRestrictModule`, which carries no hypothesis.

**The two compatibility isomorphisms of `CategoryTheory.Adjunction.restrictFullyFaithful` are
identities.** Each restricted functor is by construction `CategoryTheory.ObjectProperty.lift` of
the composite of the inclusion with the ambient functor, and `liftCompιIso` of such a lift is
`Iso.refl`. This is what makes `isIso_restrictAdjunction_unit_app` a one-line reflection of
invertibility along the fully faithful inclusion rather than a diagram chase.

**`mapDerivedCategoryHomologyIso` is stated for a general exact functor.** The library has the
corresponding isomorphism only at the specific functors that consume it — the sheafification
functor of [Stacks, Tag 06Z0] gets it inlined inside
`AlgebraicGeometry.isQuasicoherent_homology_mapDerivedCategory_obj` — and the same three-step
factorisation through `Functor.mapDerivedCategoryFactors`,
`DerivedCategory.homologyFunctorFactors` and `ShortComplex.mapHomologyIso` serves every exact
functor, so it is stated once here.

## References

* [Stacks Project, Tag 070W](https://stacks.math.columbia.edu/tag/070W)
* [Stacks Project, Tag 070U](https://stacks.math.columbia.edu/tag/070U)
* [Stacks Project, Tag 070V](https://stacks.math.columbia.edu/tag/070V)
* [Stacks Project, Tag 06VM](https://stacks.math.columbia.edu/tag/06VM)
* [Stacks Project, Tag 06VI](https://stacks.math.columbia.edu/tag/06VI)
* [Stacks Project, Tag 06UP](https://stacks.math.columbia.edu/tag/06UP)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 04BD](https://stacks.math.columbia.edu/tag/04BD)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace DerivedCategoryB

/-! ### An exact functor and the subcategories `D_B` -/

section Exact

variable {A A' : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
  [Category A'] [Abelian A'] [HasDerivedCategory A']
  (G : A ⥤ A') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- An exact additive functor commutes with the cohomology functors of the unbounded derived
category. On a complex the comparison is `ShortComplex.mapHomologyIso`; it descends to the
derived category because both sides factor through the localisation at the
quasi-isomorphisms. -/
public def mapDerivedCategoryHomologyIso (n : ℤ) :
    G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor A' n ≅
      DerivedCategory.homologyFunctor A n ⋙ G := by
  let e : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      HomologicalComplex.homologyFunctor A' (ComplexShape.up ℤ) n ≅
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n ⋙ G :=
    NatIso.ofComponents (fun P ↦ (P.sc n).mapHomologyIso G) (fun φ ↦
      ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) n).map φ) G)
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ (G.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor A' n))
    (DerivedCategory.Q ⋙ (DerivedCategory.homologyFunctor A n ⋙ G)) _ _
    (Functor.isoWhiskerRight G.mapDerivedCategoryFactors
        (DerivedCategory.homologyFunctor A' n) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (G.mapHomologicalComplex (ComplexShape.up ℤ))
        (DerivedCategory.homologyFunctorFactors A' n) ≪≫ e ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors A n).symm G)

end Exact

end DerivedCategoryB

end
