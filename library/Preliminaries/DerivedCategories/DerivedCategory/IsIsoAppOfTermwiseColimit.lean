/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/IsIsoAppOfTermwiseColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedColimits
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Preliminaries.DerivedCategories.StupidTruncation
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Localization
public import Mathlib.CategoryTheory.Whiskering
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Mathlib.Algebra.Category.MonCat.Shrink
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Yoneda
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Logic.Small.Set
public import Preliminaries.SitesAndSheaves.MorphismOfSites
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Coverage
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Preliminaries.DerivedCategories.Sites.Simplicial.DerivedSystem
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Abel
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Functor.Flat
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.DerivedCategories.PostnikovSystems
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import Preliminaries.MoreOnAlgebra.HomologyColimit

/-!
# A morphism of exact functors commuting with direct sums is invertible on a termwise colimit

Let `A` and `B` be Grothendieck abelian categories and let `L, R : D(A) ⥤ D(B)` be exact functors
commuting with countable direct sums. For a morphism `φ : L ⟶ R` and a system
`S : ℕ ⥤ C(A)` of complexes, if `φ` is invertible at every `Q(Sₙ)` then it is invertible at
`Q(colim Sₙ)`.

This is the "our functors commute with direct sums, hence with homotopy colimits" step of the
proof of [Stacks, Tag 0F1N]. `Q(colim Sₙ)` is a derived colimit of the `Q(Sₙ)`, with the images
of the colimit coprojections as coprojections ([Stacks, Tag 0949]). `L` and `R` carry it to
derived colimits of the image systems ([Stacks, Tag 090Z]), and the cohomology functors
`Hⁱ : D(B) ⥤ B`, which are homological and commute with countable direct sums, turn those into
ordinary colimits ([Stacks, Tag 0CRK]). So `Hⁱ(φ)` at `Q(colim Sₙ)` is the colimit of the
`Hⁱ(φ)` at the `Q(Sₙ)`, an isomorphism, and the `Hⁱ` detect isomorphisms of `D(B)`.

Only the naturality of `φ` is used, never a compatibility of `φ` with the shifts: the
argument runs on cohomology objects, where the coprojections of the derived colimits are images
of morphisms of `D(A)`.

The case used is the tower of stupid truncations `σ^{≥-n}K` of a complex `K`, whose colimit is
`K`. It gives the reduction of the source to bounded below objects:
`isIso_app_of_forall_isGE`.

## References

* [Stacks Project, Tag 0F1N](https://stacks.math.columbia.edu/tag/0F1N)
* [Stacks Project, Tag 0949](https://stacks.math.columbia.edu/tag/0949)
* [Stacks Project, Tag 0CRK](https://stacks.math.columbia.edu/tag/0CRK)
-/

@[expose] public section

universe w₁ w₂ z₁ z₂ v₁ v₂ u₁ u₂

open CategoryTheory Limits Pretriangulated

namespace DCAG.DerivedCategoryColimit

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [IsGrothendieckAbelian.{w₁} A]
  [HasDerivedCategory.{z₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [IsGrothendieckAbelian.{w₂} B]
  [HasDerivedCategory.{z₂} B]

omit [HasDerivedCategory A] in
/-- In a Grothendieck abelian category countable direct sums exist and are exact. -/
theorem hasExactCountableDirectSums : HasExactCountableDirectSums A where
  hasCoproducts := inferInstance
  exact_colim := fun J _ => by
    have : HasExactColimitsOfShape (Discrete J) A :=
      HasExactColimitsOfShape.of_domain_equivalence A (Discrete.equivalence Equiv.ulift.{w₁})
    exact ⟨inferInstance, inferInstance⟩

/-- The localization functor of a Grothendieck abelian category, at any model of its derived
category, preserves countable direct sums (Stacks 0A5L). -/
theorem preservesColimitsOfShape_discrete_nat_Q :
    PreservesColimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := A)) :=
  derivedCategory_Q_preservesCoproductsOfShape A hasExactCountableDirectSums ℕ

/-- The cohomology functors of the derived category of a Grothendieck abelian category, at any
model, preserve countable direct sums: so do the localization functor and the cohomology of
complexes, countable direct sums being exact. -/
theorem preservesColimitsOfShape_discrete_nat_homologyFunctor (i : ℤ) :
    PreservesColimitsOfShape (Discrete ℕ) (DerivedCategory.homologyFunctor B i) := by
  have := preservesColimitsOfShape_discrete_nat_Q (A := B)
  have : HasExactColimitsOfShape (Discrete ℕ) B :=
    HasExactColimitsOfShape.of_domain_equivalence B (Discrete.equivalence Equiv.ulift.{w₂})
  have := DCAG.HomologyColimit.preservesColimitsOfShape_homologyFunctor (A := B)
    (J := Discrete ℕ) (ComplexShape.up ℤ) i
  have : PreservesColimitsOfShape (Discrete ℕ)
      (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor B i) :=
    preservesColimitsOfShape_of_natIso (DerivedCategory.homologyFunctorFactors B i).symm
  exact preservesColimitsOfShape_discrete_of_essSurj_comp DerivedCategory.Q _ ℕ

end DCAG.DerivedCategoryColimit
