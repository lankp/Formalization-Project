/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/LocallyConstant/DerivedTensorBoundedAbove.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.ModulesOnSites.Sheaf.ConstantSheafHom
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Subobject.Basic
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
public import Preliminaries.Tags.StacksAttribute

/-!
# Locally constant cohomology of a derived tensor product, bounded above

Let `(C, J)` be a site and `Λ` a Noetherian commutative ring. Stacks Tag 094H asserts that for
`K, L` in `D^-(C, Λ)` whose cohomology sheaves are locally constant sheaves of `Λ`-modules of
finite type, the cohomology sheaves of `K ⊗^L_Λ L` are again locally constant of finite type.

The source's proof has two halves. The first is a reduction: `H^i(K ⊗^L L)` is computed by the
truncations `τ^{≥ i-1}K` and `τ^{≥ i-1}L`, which are bounded, so it suffices to treat bounded
`K` and `L`. The second half treats the bounded case by invoking Tag 094G to replace `K` and
`L`, locally on the site, by bounded complexes of locally constant sheaves of finite type, then
by bounded above complexes of finite free `Λ`-modules, for which the derived tensor product is
the ordinary total tensor product and the conclusion is termwise.

This file proves the **first half in full**, and the **termwise statement** which is what the
second half needs once the complexes have been produced. It does not produce them; see
"What is not proved".

## Main results

* `DCAG.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_mapBifunctor`: **Tag 094H, the
  termwise conclusion** — each term of the total tensor complex of two bounded above complexes
  of locally constant sheaves of finite type is locally constant of finite type.

## Implementation notes

The reduction is stated for an abstract bifunctor `T` on `D(A)` because nothing about the
derived tensor product enters it beyond exactness in each variable and the estimate
`K.IsLE a → L.IsLE b → ((T.obj K).obj L).IsLE (a + b)`. Both are fields (or immediate
consequences of fields) of the derived tensor product data of Tag 06YU, and keeping them as
hypotheses means this half of Tag 094H is independent of which construction of the derived
tensor product a client uses, and of the category in which the sheaves of `Λ`-modules are
modelled.

The reduction itself replaces `K` by `τ^{> i-b-1}K` and `L` by `τ^{> i-a-1}L`, where `a` and `b`
bound `K` and `L` above. Each replacement sits in a distinguished triangle whose remaining
vertex is `τ^{≤ ·}` of the original, and the boundedness estimate puts
`T(τ^{≤ i-b-1}K, L)` and `T(τ^{> i-b-1}K, τ^{≤ i-a-1}L)` in degrees `≤ i - 1`; so `H^i` of the
second map of each triangle is both mono and epi, by the long exact sequence of a distinguished
triangle, and therefore invertible. Truncation preserves the property of all cohomology sheaves
by the same argument applied to the truncation triangle.

The termwise statement is the decomposition of the degree `n` term of a total complex as the
coproduct of the `T(P^p, Q^q)` with `p + q = n`. Two strict bounds above make the set of
contributing `p` finite — it is `Finset.Icc (n - b) a` — and the complementary summands are
zero, so the inclusions of the contributing summands are already a colimit cofan. The property
is then read off from closure under finite coproducts, which a weak Serre class has: it contains
zero, is closed under isomorphism, and contains biproducts of its objects, so
`ObjectProperty.IsClosedUnderFiniteCoproducts` follows from `ObjectProperty.prop_biprod`.

The descent datum of the cofan is a map out of `T(P^p, Q^q)` for each `p + q = n`, while the
cofan is indexed by `p` alone with second index `n - p`, so the datum transports along
`q = n - p`. The transport is an `eqToHom` inside the proof of a `Prop` and never enters a
definition: substituting the equality instead, which would avoid it, leaves the descent map
behind an `Eq.ndrec` that `HomologicalComplex.ι_mapBifunctorDesc` cannot rewrite under.

The module universe is `max u v w` and the coefficient ring is taken in `Type (max u v w)`, as
in `StacksFrontier.CategoryTheory.Sites.LocallyConstant.TensorFiniteType`: the monoidal structure
on `ModuleCat.{s} Λ` requires `Λ : Type s`, and that choice keeps `u`, `v`, `w` free while
making every sheafification hypothesis automatic.

## What is not proved

The **bounded case** of Tag 094H is not proved, so Tag 094H is not proved. What is missing is
exactly the production of the two complexes the termwise statement consumes, and it needs two
inputs this file does not have.

The general case of Tag 094G, the induction on the number of nonzero cohomology sheaves, is
**not among them**: it is formalized as
`DCAG.ConstantSheaf.exists_cover_isRepresentedByLocallyConstantComplex_of_isGE_of_isLE` in
`StacksFrontier.CategoryTheory.Sites.LocallyConstant.BoundedComplexInduction`, of which
`DCAG.ConstantSheaf.exists_cover_isRepresentedByLocallyConstantComplex` is the base case.

* A replacement of a bounded complex of finitely generated `Λ`-modules by a bounded above
  complex of finite free ones. Over a Noetherian `Λ` this exists, degreewise, because the
  kernels stay finitely generated, and the constant sheaf on a free module is flat, so the
  resulting complex of constant sheaves is K-flat and computes the derived tensor product. None
  of that is formalized here.
* Compatibility of the derived tensor product with restriction to a slice site. Tag 094G's
  conclusion is a statement about the restrictions of `K` and `L` to the members of a covering
  family, so the derived tensor product of the restrictions must be the restriction of the
  derived tensor product before
  `DCAG.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_of_local` can assemble the
  conclusion. Restriction to a slice site is exact and monoidal, so this is expected, but it is
  a property of the chosen derived tensor product and is not among the hypotheses carried here.

## References

* [Stacks Project, Tag 094H](https://stacks.math.columbia.edu/tag/094H)
* [Stacks Project, Tag 094G](https://stacks.math.columbia.edu/tag/094G)
* [Stacks Project, Tag 093U](https://stacks.math.columbia.edu/tag/093U)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.ConstantSheaf

universe w v u

/-! ### Terms of a total complex -/

section TotalComplex

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Preadditive A] [Preadditive B] [Preadditive D]

/-- A weak Serre class is closed under finite coproducts: it contains zero, is closed under
isomorphism, and contains the biproduct of any two of its objects. -/
theorem isClosedUnderFiniteCoproducts_of_isWeakSerreClass {E : Type*} [Category* E] [Abelian E]
    (W : ObjectProperty E) [W.IsWeakSerreClass] : W.IsClosedUnderFiniteCoproducts := by
  have : W.IsClosedUnderBinaryCoproducts :=
    ObjectProperty.IsClosedUnderColimitsOfShape.mk' (fun _ ⟨F, hF⟩ => W.prop_of_iso
      ((biprod.isoCoprod _ _).trans (HasColimit.isoOfNatIso (diagramIsoPair F)).symm)
      (W.prop_biprod (hF ⟨.left⟩) (hF ⟨.right⟩)))
  exact ObjectProperty.IsClosedUnderFiniteCoproducts.mk'

end TotalComplex

end DCAG.ConstantSheaf

end
