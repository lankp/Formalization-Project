/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Cotangent/SheavesOfRings/CotangentComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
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
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.ModulesOnSites.Differentials

/-!
# The cotangent complex of a morphism of sheaves of rings

For a morphism `f : A ⟶ B` of sheaves of commutative rings on a site, the standard resolution
supplies an augmented simplicial sheaf of `A`-algebras `P_•`. Extending the sheaves of relative
differentials `Ω_{P_n/A}` along the augmentation `P_n ⟶ B` gives a simplicial sheaf of
`B`-modules `Ω_{P_•/A} ⊗_{P_•} B`, and its alternating-face complex is the cotangent complex
of `f`.

## Main definitions

* `CategoryTheory.Sheaf.resolutionAugmentation` is its map to `B`.

## Main results

* `CategoryTheory.Sheaf.cotangentComplex_degreeIso` identifies degree `-n` with the base-changed
  differentials in degree `n` of the standard resolution.

## Implementation notes

The sheaf of differentials is the corepresenting object of the derivations functor. The
base-changed differentials are constructed through their universal property rather than by
choosing a tensor-product presentation: the specification of `cotangentSimplicialModule` is the
natural equivalence `Hom_B(B ⊗_{P_n} Ω_{P_n/A}, M) ≃ Der_A(P_n, M)`, and its compatibility with
every simplex map specifies the canonical face and degeneracy maps. The equivalence is obtained
from the extension–restriction adjunction for sheaves of modules, and the simplex maps are
obtained by transposing precomposition of derivations.

The associated complex `cotangentComplex` is the alternating-face complex, reindexed so that
simplicial degree `n` lies in cohomological degree `-n`. The degree isomorphisms, the
differential formula and the positive-degree vanishing give its termwise interface without
unfolding this reindexing. `cotangentComplexDerived` is its image under the localization
functor; the derived-category instance chooses a localization, and is not an additional
condition on the morphism of sheaves.

The site-object and site-morphism universes are independent of the universe of sections.
Sheafification of abelian groups in the common coefficient universe is transported from a small
model of the site, so the site is not required to be a small category.

## References

* [Stacks Project, Tag 08SS](https://stacks.math.columbia.edu/tag/08SS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open AlgebraicGeometry.SheafOfModules (derivationsFunctor)
open DCAG.Sheaves.RingedToposModules (extendScalars extendRestrictScalarsAdjunction)

universe u v w t

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- Abelian-group sheafification in a universe containing the site. -/
instance hasSheafifyAddCommGrpCat : HasSheafify J AddCommGrpCat.{max u v w} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{max u v w, v, u} J

/-- In this universe, sheafification inverts exactly the locally bijective maps. -/
instance wEqualsLocallyBijectiveAddCommGrpCat :
    J.WEqualsLocallyBijective AddCommGrpCat.{max u v w} := by
  let : ((equivSmallModel.{max u v w} C).inverse.inducedTopology J).WEqualsLocallyBijective
      AddCommGrpCat.{max u v w} :=
    CategoryTheory.smallSiteWEqualsLocallyBijective _
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{v, _, u, _, max u v w} J

/-! ## Uniqueness of the base-changed simplicial module

`cotangentSimplicialModule` is a choice of `CotangentSimplicialModuleData`, and
`cotangentComplex` is built from that choice. The data is a corepresentation of the derivations
of the standard resolution, so it is unique up to a unique isomorphism; this section proves it,
so that any other construction of `Ω_{P_•/A} ⊗_{P_•} B` computes the same cotangent complex.
-/

end CategoryTheory.Sheaf

end
