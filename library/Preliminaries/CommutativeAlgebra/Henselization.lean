/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Cotangent/Henselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Etale.Weakly
public import Preliminaries.CommutativeAlgebra.DiagonalVanishing
public import Preliminaries.MoreOnAlgebra.Tor.Presentation
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.Data.Finset.Order
public import Mathlib.Data.Finsupp.Ext
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelian
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Category.Ring.Adjunctions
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
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.DerivedCategories.Elementary
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Flat.Stability
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification
public import Preliminaries.ModulesOnSites.Differentials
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
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs

/-!
# The cotangent complex of a henselization

Let `(R, 𝔪, κ)` be a local ring and let `R → Rh` be a henselization of `R` with residue field a
prescribed extension `κ ⊆ L`, in the sense of `IsLocalRing.IsHenselization`. A henselization is
an ind-étale `R`-algebra, so the vanishing of `L_{P/R}` for `P` étale over `R`
(item (5) of [Stacks, Tag 08R2]) and the compatibility of the cotangent complex with filtered
colimits (item (6) of the same lemma) give `L_{Rh/R} = 0`. At `L = κ` that is item (7) of
[Stacks, Tag 08R2] and at `L = κ^sep` it is item (8).

## Implementation notes

*Why Proposition 08QX appears as a family.* Item (5) of [Stacks, Tag 08R2],
`CommAlgCat.isZero_cotangentComplexDerived_of_etale`, takes the distinguished triangle of
Proposition 08QX for the diagonal tower `P → P ⊗_R P → P` as a parameter, because this file is
upstream of Proposition 08QX (`CommAlgCat.productFundamentalTriangle_distinguished` of
`StacksFrontier.Cotangent.Triangle.ProductDescent`). The route to items (7) and (8) applies item
(5) at every étale stage of a presentation of `Rh` as a filtered colimit, and the index category
of that presentation is produced by the existential statement `CategoryTheory.ObjectProperty.ind`
inside the proof, so it cannot appear in the statement. The parameter is therefore quantified
over the étale algebras rather than over the stages: `CommAlgCat.HasEtaleDiagonalTriangle R`.
That is exactly the instance of Proposition 08QX item (5) needs, at every ring where the proof
needs it, and nothing more. `CommAlgCat.hasEtaleDiagonalTriangle` of
`StacksFrontier.Cotangent.HenselizationUnconditional` proves it for every ring from Proposition
08QX.

*The forgetful functor to rings.* `IsLocalRing.IsHenselization.ind_etale` presents a
henselization as a filtered colimit in `CommAlgCat R`, whereas item (6)
(`CommAlgCat.cotangentComplex_isZero_of_filtered_colimit`) is stated for a system in
`CommRingCat`. The bridge is
`CommAlgCat.preservesColimitsOfShape_forget₂CommRingCat`: the equivalence
`CategoryTheory.commAlgCatEquivUnder` identifies `CommAlgCat R` with `Under (CommRingCat.of R)`,
whose forgetful functor preserves filtered colimits.

*Invariance under isomorphism.* Item (6) concludes about the chosen colimits
`colimit A → colimit B`, which for the system at hand are isomorphic to, but not equal to,
`R → Rh`. `CommAlgCat.isZero_cotangentComplexDerived_of_bijective_square` moves the conclusion
across such an isomorphism. It is obtained from the degreewise colimit statement of
[Stacks, Tag 08S9] (`CommAlgCat.isDirectedColimitOfTypes_cotangentComplexAb`) applied to the
*constant* system on `A → B`: for a constant system whose transition maps are the identity, the
assertion that the comparison maps exhibit the target as the colimit is precisely the assertion
that they are bijective, so the induced map of complexes of abelian groups is an isomorphism in
every degree, and acyclicity transfers. The same lemma also reconciles the `Algebra` instance
`CommAlgCat.of` carries with the one item (6) builds from the underlying ring map.

## References

* [Stacks Project, Tag 08R2](https://stacks.math.columbia.edu/tag/08R2), items (5) to (8).
* [Stacks Project, Tag 08S9](https://stacks.math.columbia.edu/tag/08S9), the compatibility with
  filtered colimits.
* [Stacks Project, Tag 04GQ](https://stacks.math.columbia.edu/tag/04GQ), the definition of the
  henselization and of a strict henselization.
* [Stacks Project, Tag 08QX](https://stacks.math.columbia.edu/tag/08QX), the fundamental
  triangle, taken here as a parameter and supplied in
  `StacksFrontier.Cotangent.HenselizationUnconditional`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped TensorProduct

universe u v w

attribute [local instance] HasDerivedCategory.standard

namespace CommAlgCat

attribute [local instance] diagonalAlgebra

/-- **Forgetting the algebra structure preserves filtered colimits of algebras.** The
equivalence `CategoryTheory.commAlgCatEquivUnder` identifies `CommAlgCat A` with
`Under (CommRingCat.of A)`, and the forgetful functor of an under category preserves filtered
colimits. -/
theorem preservesColimitsOfShape_forget₂CommRingCat (A : Type u) [CommRing A] (J : Type u)
    [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (forget₂ (CommAlgCat.{u} A) CommRingCat) := by
  have : IsConnected J := IsFiltered.isConnected J
  change PreservesColimitsOfShape J
    ((commAlgCatEquivUnder (.of A)).functor ⋙ Under.forget (CommRingCat.of A))
  infer_instance

end CommAlgCat

end
