/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/FShriekGeometricStalkPBCSets.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.DescentFullyFaithful
public import SchemeTheory.EtaleCohomology.Etale.SupportSections
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Topology.LocallyClosed
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import Mathlib.Algebra.Category.Grp.LargeColimits
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.Unramified.Field
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import Preliminaries.SetTheory.FiniteType
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import SchemeTheory.EtaleCohomology.StalkIsomorphismCriterion
public import SchemeTheory.TopologiesOnSchemes.Etale.BoundedCovering
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Mathlib.CategoryTheory.Action.Continuous
public import SchemeTheory.EtaleCohomology.GeometricPointFiber
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Subobject.MonoOver
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import SchemeTheory.Descent.ProperFpqcLocalAtTarget
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Over
public import SchemeTheory.EtaleCohomology.IntegralPushforwardBoundedSite
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import SchemeTheory.MoreOnGroupoidSchemes.OverPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import SchemeTheory.GroupoidSchemes.Stabilizer.Restriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.Varieties.Geometrically.BaseChange
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeContinuous
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.DerivedCategories.HomotopyCategory.Adjunction
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.CategoryTheory.Localization.HomEquiv
public import SchemeTheory.EtaleCohomology.SmallEtaleAbelianDerivedFunctors
public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.Categories.Adjunction.UniqueComp
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.RingTheory.Smooth.NoetherianDescent
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.PurelyInseparableDecomposition
public import Preliminaries.SetTheory.OpenCover
public import SchemeTheory.TopologiesOnSchemes.Etale.BaseChangeCommutation
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRepresentable
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallToBigTopos
public import Preliminaries.Categories.Adjunction.MatesChangeOfCategories
public import SchemeTheory.EtaleCohomology.IntegralPushforwardExact
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso
public import Preliminaries.DerivedCategories.LocalizationLeftKanExtension
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import SchemeTheory.EtaleCohomology.GlobalSectionsClosed.InverseImage
public import SchemeTheory.EtaleCohomology.DerivedEtale
public import SchemeTheory.EtaleCohomology.LocalAcyclicity.VanishingCyclesFibre
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.GeometricPointStalk
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.MorphismProperty
import all Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.AlgebraicGeometry.Sites.Etale
import all Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Functors
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Etale
public import SchemeTheory.LimitsOfSchemes.LimitUniverse.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.Tactic.TFAE
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Connected.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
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
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Jacobson.Ideal
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Topology.Sheaves.LocalPredicate
public import Mathlib.Topology.Spectral.Basic
public import Preliminaries.Topology.Spectral.ConstructiblyClosedStable
public import Preliminaries.Topology.Spectral.QuasiCompactOpenInter
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.SheavesOnSpaces.Functors.Pullback.SheafStalk
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.CategoryTheory.Limits.MonoCoprod
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Preliminaries.SitesAndSheaves.Density
public import Preliminaries.SitesAndSheaves.QuasiCompact
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ExtensionByInitial
public import Preliminaries.SheavesOnSpaces.Sheaf.Constant
public import Mathlib.Topology.Spectral.Hom
public import Mathlib.CategoryTheory.Limits.Types.Coequalizers
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Category.Profinite.Product
public import Preliminaries.Topology.Spectral.ConstructibleTopology
public import Preliminaries.Topology.Spectral.InverseLimits
public import Preliminaries.SheavesOnSpaces.Limits.PullbackSections
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.SheavesOnSpaces.Limits.GermPullbackComparison
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.Topology.Spectral.ConstructiblyClosed
public import Mathlib.CategoryTheory.Limits.Preserves.Lattice
public import Mathlib.CategoryTheory.ShrinkYoneda
public import Mathlib.CategoryTheory.Sites.Precoverage.Subsheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.DegreeStratification
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleDiagonalComplement
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteSubalgebra.SmallSystem
public import Preliminaries.Categories.FilteredCardIndex.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Presentable.Finite
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Finiteness
public import SchemeTheory.PropertiesOfSchemes.FiniteAlgebraLimitPresentation.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.Logic.Small.Basic
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import SchemeTheory.MorphismsOfSchemes.RelativeSpec.FilteredLimit
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.ConcreteCategory.ReflectsIso
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
import all Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Jacobson.Radical
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.HenselianRetraction
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.IndEtale
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.QuasiFinite.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.SteinFactorization.ConnectedFibres
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Topology.Maps.Basic
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Whiskering
public import SchemeTheory.EtaleCohomology.ExtensionByZero.Basic
public import SchemeTheory.Varieties.Geometrically.ConnectedAffine
public import Preliminaries.CommutativeAlgebra.GeometricallyConnected
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Types
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationConeBase
public import Mathlib.CategoryTheory.Sites.CoverLifting
import all Mathlib.CategoryTheory.Limits.HasLimits
import all Mathlib.CategoryTheory.MorphismProperty.Basic
import all Mathlib.AlgebraicGeometry.Sites.Small
import all Mathlib.CategoryTheory.MorphismProperty.Comma
import all Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections over the geometric fibre of a proper morphism come from étale neighbourhoods

Let `f : X ⟶ Y` be a proper morphism of a big étale site and `ȳ` a geometric point of `Y`. This
file proves that every global section over the geometric fibre `X_ȳ` of the inverse image of a
sheaf on the small étale site of `X` is pulled back from a section over `X_V = V ×_Y X` for some
étale neighbourhood `(V, v̄)` of `ȳ`. This is the surjectivity half of proper base change in
degree `0` ([Stacks, Tag 095T](https://stacks.math.columbia.edu/tag/095T)), used for the stalks of
`f_!` ([Stacks, Tag 0F76](https://stacks.math.columbia.edu/tag/0F76)).

The proof follows the source. A section over `X_ȳ` extends to the base change of `X` to the strict
henselization `Spec(𝒪^{sh}_{Y,ȳ})` (Stacks 0A3S and 0A3I). That base change is the limit of the
base changes `X_V` over a small cofinal family of affine étale neighbourhoods of `ȳ`, which are
quasi-compact and quasi-separated since `f` is proper, with affine transition morphisms. So the
extension comes from a section over some `X_V` (Stacks 03Q9). Pulling back along the composite
`X_ȳ ⟶ X ×_Y Spec(𝒪^{sh}_{Y,ȳ}) ⟶ X_V` is the composite of the two pullbacks, and that composite
is the morphism `X_ȳ ⟶ X_V` of the big étale site.

## References

* [Stacks Project, Tag 095T](https://stacks.math.columbia.edu/tag/095T)
* [Stacks Project, Tag 03Q9](https://stacks.math.columbia.edu/tag/03Q9)
* [Stacks Project, Tag 0F76](https://stacks.math.columbia.edu/tag/0F76)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u v

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- **The canonical geometric point of the strict henselization maps to the chosen lift in every
affine étale neighbourhood.** The leg of the limit cone at a member `(V, v̄)` of the small affine
family, precomposed with the canonical geometric point of the strict henselization, is `v̄`. Both
are morphisms into an affine scheme, and on global functions both evaluate a function at the
geometric point through `v̄` (`structureSheafStalkToGeometricField_ι` and
`strictHenselizationCone_π_appTop_affine`). -/
theorem geometricPointToStrictHenselization_comp_strictHenselizationAffineCone_π_app
    (a : etaleNeighborhoodAffineIndex B S hS s) :
    geometricPointToStrictHenselization B S hS s ≫
        (strictHenselizationAffineCone B S hS s).π.app a =
      ((etaleNeighborhoodAffineInclusion B S hS s).obj a).2.1 := by
  refine ext_of_isAffine ((Scheme.Hom.comp_appTop _ _).trans ?_)
  rw [← cancel_mono (Scheme.ΓSpecIso (CommRingCat.of s.residueField)).hom,
    Category.assoc, geometricPointToStrictHenselization, Scheme.ΓSpecIso_naturality]
  ext b
  have h1 := strictHenselizationCone_π_appTop_affine B S hS s a b
  have h2 := congrArg (fun φ => φ b) (structureSheafStalkToGeometricField_ι B S hS s
    (op ((etaleNeighborhoodAffineInclusion B S hS s).obj a)))
  exact (congrArg (structureSheafStalkToGeometricField B S hS s) h1).trans h2

end AlgebraicGeometry
