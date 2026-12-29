/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Cotangent/DiagonalVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.AlgebraicTopology.DoldKan.PInfty
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Quotient
public import Preliminaries.SimplicialMethods.SimplicialObject.Copower
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.EpiMono
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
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
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.Data.Finset.Order
public import Mathlib.Data.Finsupp.Ext
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelian
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.ModulesOnSites.RingedTopos
public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.CategoryTheory.PUnit
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.Factorizations.CM5a
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.AlternatingConst
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Sites.Point.Presheaf
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Basic
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Generator.Presheaf
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Preliminaries.CohomologyOnSites.ChaoticSite.DerivedColimitPointResolution
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Preliminaries.MoreOnAlgebra.Tor.Independence
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncLEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.TruncGEResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.PCellularComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.UnboundedComplexes.LeftDerivedFunctor
public import Preliminaries.DerivedCategories.HomotopyCategory.Adjunction
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.EpiResData
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.SuccPred.Int
public import Mathlib.Tactic.Ring.Basic
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Mathlib.CategoryTheory.Limits.IsConnected
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE
public import Mathlib.CategoryTheory.Category.ULift
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingForget
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.CommutativeAlgebra.Tor.TorOneBaseChange
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.DerivedCategories.Elementary
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp

/-!
# Vanishing of the cotangent complex read off the diagonal

Let `A → B` be a ring map with no higher self-Tor of `B` over `A` and with
`L_{B/(B ⊗_A B)} = 0`. Then `L_{B/A} = 0` in `D(B)`, which is [Stacks, Tag 08R1].

The source's proof is the one carried out here. Base change along the square
```
A  --→  B
|       |
B  --→  B ⊗_A B
```
is a derived pushout exactly because the higher `Tor^A_i(B, B)` vanish, so [Stacks, Tag 08QQ]
gives `L_{B/A} ⊗^𝐋_B (B ⊗_A B) = L_{(B ⊗_A B)/B}`. The fundamental triangle of the tower
`B → B ⊗_A B → B`, whose second map is the multiplication, reads

`L_{(B ⊗_A B)/B} ⊗^𝐋_{(B ⊗_A B)} B ⟶ L_{B/B} ⟶ L_{B/(B ⊗_A B)}`;

its middle vertex vanishes because `B` is a polynomial algebra over itself and its third vertex
vanishes by hypothesis, so its first vertex vanishes. Composing the two base changes along
`B → B ⊗_A B → B`, whose composite is the identity, identifies that first vertex with `L_{B/A}`.

## Main definitions

* `CommAlgCat.diagonalAlgebra`: `B` as an algebra over `B ⊗_A B` through the multiplication map.

## Implementation notes

*Both hypotheses of the source are load-bearing.* `hTor`, the vanishing of the higher
`Tor^A_i(B, B)`, is what makes the displayed square a derived pushout and is consumed by
`CommAlgCat.derivedCotangentComplexBaseChangeIso` ([Stacks, Tag 08QQ]) inside
`CommAlgCat.cotangentComplexDerived_iso_fundamentalVertex₁_diagonal`; without it that lemma does
not apply and the first vertex of the triangle is not `L_{B/A}`. `hCot`, the vanishing of
`L_{B/(B ⊗_A B)}`, is the third vertex of the triangle and is consumed by
`CategoryTheory.Pretriangulated.Triangle.isZero₁_of_isZero₂₃`. The hypothesis `hCot` is the
vanishing of `CommAlgCat.fundamentalVertex₃ (B ⊗_A B) B`, which is
`DerivedCategory.Q.obj (CommAlgCat.cotangentComplex (B ⊗_A B) (CommAlgCat.of (B ⊗_A B) B))`, the
relative cotangent complex of the multiplication map as an object of `D(B)`, so it is the
source's hypothesis and not the vanishing of an auxiliary zero object.

*The triangle as a parameter.* The theorem here takes the distinguished triangle on the three
vertices of the display 92.7.0.1 for the tower `B → B ⊗_A B → B` as a parameter `hT`, in the
spelling of `CommAlgCat.fundamentalVertex₁`, `CommAlgCat.fundamentalVertex₂` and
`CommAlgCat.fundamentalVertex₃`, because this file is upstream of Proposition 08QX. Proposition
08QX is proved in the library, for arbitrary ring maps, as
`CommAlgCat.productFundamentalTriangle_distinguished` of
`StacksFrontier.Cotangent.Triangle.ProductDescent`, and
`CommAlgCat.isZero_cotangentComplexDerived_of_torIndependent_unconditional` of
`StacksFrontier.Cotangent.EtaleVanishingUnconditional` supplies `hT` from it: that declaration is
[Stacks, Tag 08R1] with exactly the source's hypotheses, and carries the tag.

*Which inclusion is which.* `B ⊗_A B` is a `B`-algebra through `b ↦ b ⊗ 1`, which is the
instance Mathlib provides, and `L_{(B ⊗_A B)/B}` is taken relative to it. The base change of
[Stacks, Tag 08QQ] is along the *other* inclusion `b ↦ 1 ⊗ b`; it is that map whose composite
with the multiplication is the identity of `B`, which is what
`CommAlgCat.algebraMap_diagonalAlgebra_comp_includeRight` records and what the composition
isomorphism of derived extension of scalars then turns into the identity functor. The source does
not distinguish the two inclusions, and the statement is symmetric in them.

*The multiplication as an instance.* `CommAlgCat.diagonalAlgebra` is the algebra structure on `B`
over `B ⊗_A B` given by `Algebra.TensorProduct.lmul'`, i.e. `b ⊗ b' ↦ b b'`. It is attached as a
`local instance` so that the three vertices of the display can be written with the abbreviations
of `StacksFrontier.Cotangent.Triangle.FundamentalDisplay`; it appears explicitly in the elaborated
statements, so a consumer gets the multiplication map and no other `B ⊗_A B`-algebra structure
on `B`.

## References

* [Stacks Project, Tag 08R1](https://stacks.math.columbia.edu/tag/08R1)
* [Stacks Project, Tag 08QQ](https://stacks.math.columbia.edu/tag/08QQ), base change along a
  derived pushout square.
* [Stacks Project, Tag 08QH](https://stacks.math.columbia.edu/tag/08QH), through
  `CommAlgCat.isZero_cotangentComplex_self`, the vanishing of `L_{B/B}`.
* [Stacks Project, Tag 08QS](https://stacks.math.columbia.edu/tag/08QS), the display, and
  [Stacks Project, Tag 08QX](https://stacks.math.columbia.edu/tag/08QX), that it is
  distinguished.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct

universe u

attribute [local instance] HasDerivedCategory.standard

namespace CommAlgCat

/-- **`B` as an algebra over `B ⊗_A B` through the multiplication map** `b ⊗ b' ↦ b b'`. This is
the ring map whose relative cotangent complex is the `L_{B/(B ⊗_A B)}` of [Stacks, Tag 08R1]. -/
@[instance_reducible]
noncomputable def diagonalAlgebra (A : Type u) [CommRing A] (B : Type u) [CommRing B]
    [Algebra A B] : Algebra (B ⊗[A] B) B :=
  (Algebra.TensorProduct.lmul' (S := B) A).toRingHom.toAlgebra

end CommAlgCat

end
