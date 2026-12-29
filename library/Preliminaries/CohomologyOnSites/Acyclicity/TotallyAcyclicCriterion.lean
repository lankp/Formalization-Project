/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Acyclicity/TotallyAcyclicCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicSheaves
public import Preliminaries.CohomologyOnSites.FilteredColimits.ExtTowerVanishing
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.Factorizations.CM5a
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Order.Int.ConditionallyCompleteOrder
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
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.Hypercoverings.Sites.CechNerveHomology
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.SimplicialMethods.CechNerve
public import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Quotient
public import Preliminaries.SimplicialMethods.SimplicialObject.Copower
public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Sites.Pretopology
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.CategoryTheory.Generator.Sheaf
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# A criterion for total acyclicity

Let `𝒞` be a site and `𝓕` an abelian sheaf on it. [Stacks, Tag 072Y] calls `𝓕` *totally acyclic*
when `H^p(K, 𝓕) = 0` for every sheaf of sets `K` and every `p ≥ 1`, where `H^p(K, 𝓕)` is `Ext^p`
out of the free abelian sheaf `ℤ_K^♯` (`DCAG.Cohomology.cohomologyOverSheaf`). By
[Stacks, Tag 07A1] this happens exactly when

1. `H^p(U, 𝓕) = 0` for `p > 0` and every object `U` of `𝒞`, and
2. for every surjection `K' → K` of sheaves of sets the extended Čech complex
   `0 → H^0(K, 𝓕) → H^0(K', 𝓕) → H^0(K' ×_K K', 𝓕) → …` is exact.

## Implementation notes

Condition (1) is the vanishing of `Ext^p(ℤ_P^♯, 𝓕)` for every presheaf `P` representable by an
object `U`, which is `H^p(U, 𝓕)`. Condition (2) is that the augmentation
`CategoryTheory.SimplicialObject.Augmented.freeAbelianSheafEpsNat` of the Čech Hom complex is a
quasi-isomorphism, for every surjection of sheaves of sets.

## References

* [Stacks Project, Tag 07A1](https://stacks.math.columbia.edu/tag/07A1)
* [Stacks Project, Tag 072Y](https://stacks.math.columbia.edu/tag/072Y)
* [Stacks Project, Tag 079Z](https://stacks.math.columbia.edu/tag/079Z)
* [Stacks Project, Tag 01GC](https://stacks.math.columbia.edu/tag/01GC)
* [Stacks Project, Tag 00WS](https://stacks.math.columbia.edu/tag/00WS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w u

namespace DCAG.Cohomology

/-! ### `Ext`-vanishing along a short exact sequence -/

section Ext

variable {A : Type*} [Category* A] [Abelian A] [HasExt.{w} A]

/-- **`Ext`-vanishing out of an object transports along an isomorphism of that object.** -/
lemma subsingleton_ext_of_iso {X X' Y : A} (e : X ≅ X') (q : ℕ)
    (h : Subsingleton (Abelian.Ext.{w} X' Y q)) : Subsingleton (Abelian.Ext.{w} X Y q) :=
  ⟨fun a b ↦ by
    rw [ColimitsOfCohomology.ext_eq_zero_of_iso_first e q (fun c ↦ h.elim c 0) a,
      ColimitsOfCohomology.ext_eq_zero_of_iso_first e q (fun c ↦ h.elim c 0) b]⟩

end Ext

end DCAG.Cohomology

end
