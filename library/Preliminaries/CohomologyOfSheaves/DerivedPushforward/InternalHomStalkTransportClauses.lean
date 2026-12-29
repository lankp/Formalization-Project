/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomStalkTransportClauses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryTargetNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingSourceNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsTargetNaturality
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomEquivalenceTransport
public import Preliminaries.CohomologyOnSites.Sheaves.Cohomology.DerivedPushforward.InternalHomPullbackDinaturality
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.FlatDegreewise
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackInvertibility
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBoundedBelow
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison
public import Mathlib.Geometry.RingedSpace.Stalks
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.Topology.Sheaves.PUnit
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaUnitKFlat
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.Topology.Sheaves.SheafCondition.EqualizerProducts
public import Preliminaries.SimplicialMethods.SimplicialObject.Homotopy.Cosimplicial
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.AlgebraicTopology.DoldKan.PInfty
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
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
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
public import Preliminaries.SheavesOnSpaces.Functors.Pullback.SectionsAndStalks
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Stalks
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackLeftExact
public import Preliminaries.SheavesOfModules.StalkAcyclic

/-!
# The three clauses of a tensor--hom bijection, on a ringed space and over a ring

`Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomEquivalenceTransport`
consumes, for each of the two internal homs it compares, the three naturality clauses of its
tensor--hom bijection.  This file supplies all six: three for the derived internal hom of a ringed
space (Tag 08DI, whose clauses are Tag 08J8) and three for a derived tensor--hom adjunction over a
commutative ring (Tag 0A63, whose clauses are fields of the bundle).

## Main results

* `DCAG.Cohomology.DerivedInternalHomPullback.curriedSourceNatural_ringedSpace`,
  `…curriedHomDinatural_ringedSpace`, `…curriedTargetNatural_ringedSpace`: the three clauses of
  Tag 08DI on a ringed space.
* `DCAG.Cohomology.DerivedInternalHomPullback.derivedCurryHomEquiv_naturality_target_ringedSpace`
  and `…_toEquiv`: the target clause of Tag 08J8 read on a ringed space, and then with the
  additive equivalence read as a bijection.
* `DCAG.DerivedHom.DerivedHomAdjunction.sourceNatural`, `…homDinatural`,
  `…targetNatural`: the three clauses of Tag 0A63 over a commutative ring.

## Implementation notes

*Nothing is crossed here.*  The three clauses on the ringed space are stated against the
*curried* derived internal hom, which is the shape all three of Tag 08J8's clauses are proved at,
and the three over the ring are stated against the *uncurried* one, which is the shape the fields
of `DCAG.DerivedHom.DerivedHomAdjunction` are stated at.  The crossing between the two
spellings is paid inside `InternalHomEquivalenceTransport`, over arbitrary categories, by
`DCAG.Cohomology.DerivedInternalHomPullback.EquivalenceTranspose.uncurryObj_map_mkHom_id` and
its companion; paying it here instead makes each of the three declarations exceed the
elaborator's recursion depth.

*Why each clause is closed by `convert … using 1` and not by `exact`.*  Each clause of the library
is stated at a predicate of its own — `Transpose.TensorHomEquivNaturalLeft` against
`EquivalenceTranspose.CurriedSourceNatural`, and likewise for the other two — and at the
*unapplied* family `fun A B C => (RingedSite.derivedCurryHomEquiv _ A B C).toEquiv` rather than at
`tensorHomBijection`.  Either difference alone is free: swapping the predicate at a literally
identical bijection costs nothing, and swapping `tensorHomBijection Z` for the lambda costs
nothing *while the family is unapplied*, which is the observation already recorded on
`tensorHomEquivNaturalLeft_ringedSpace`.  Both at once is not free: unfolding the two predicates
puts the two spellings of the bijection under an applied `DFunLike` coercion, whose instance
argument carries the spelling of the derived tensor product, and one `isDefEq` on that equation
exhausts the elaborator's recursion depth — which is what the three declarations below used to do.
`intro` first and then `convert … using 1` settles the coercion's arguments one at a time, and
each clause goes through in seconds.  No `set_option` is involved.

*Why the structure ring is made `instance_reducible` here.*  The residual each of those `convert`
calls has to discharge is an equation between the two spellings of the bijection under a
`DFunLike` coercion whose instance argument is indexed by
`DCAG.SheafOfModules.Tensor.ringSheaf`, an ordinary definition — see the implementation notes of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorUniverseLift`.  An ordinary definition does
not unfold at `TransparencyMode.instances`, which is the transparency at which instance search and
`convert`'s own congruence closing both run, so the two readings of the index never meet there and
all three residuals are left open.  The `attribute [local instance_reducible]` below declares
nothing and changes no statement; it lets that one definition unfold where the residuals are
discharged, and the three `convert` calls then close by themselves.

*Which spelling of the bijection.*  Tag 08DI is registered on
`DCAG.SheafOfModules.derivedSheafHomTensorEquiv`, which is *defined* as
`AlgebraicGeometry.RingedSite.derivedCurryHomEquiv` at the opens site and equal to it by `rfl` as
a family.  Under an applied coercion the two are not interchangeable within the elaborator's
budget, so the clauses below are stated at the site-level spelling, which is the one Tag 08J8 is
proved at; see the implementation notes of
`Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackInvertibility`.

No `@[stacks …]` attribute is attached: each clause below is one already in the library, restated at
the predicate the transport consumes, and the tags stay where they are.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Prod

universe u

namespace DCAG.Cohomology.DerivedInternalHomPullback

open DCAG.Cohomology.DerivedInternalHomPullback.EquivalenceTranspose

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

-- This file-local attribute is needed because `DCAG.SheafOfModules.Tensor.ringSheaf`
-- carries no declaration-site `@[reducible]`; its reducibility is granted file by file
-- through local attribute entries, as here.
-- Without it the three transport clauses below are left
-- with an open `Iff` between the two spellings of the bijection.
-- Two of the three *can* be closed by restatement -- pinning
-- `(D := DerivedCategory (RingedSpace.KFlatDerivedPullback.Modules Z))` on
-- `CurriedSourceNatural` for the source clause, and `convert … using 2` then `rfl` for
-- `derivedCurryHomEquiv_naturality_target_ringedSpace` -- but the target clause cannot be, and
-- the reason is structural rather than a missing trick: it has no predicate-shaped
-- counterpart to `convert` against, so this file is where the crossing between the two
-- spellings is paid, and its statement is not free to respell because
-- `InternalHomPullbackLocality`, `InternalHomPullbackStrictlyPerfect` and
-- `InternalHomPullbackModels` all consume it.  `convert` at depths 2, 3 and 4 leaves
-- the same single `Iff`: it cannot decompose `@Eq α a b` against `@Eq α' c d` while
-- `α` and `α'` are not syntactically equal.
attribute [local instance_reducible] DCAG.SheafOfModules.Tensor.ringSheaf

variable (Z : RingedSpace.{u, u})

/-- The bijection of Tag 08DI on a ringed space, at the spelling Tag 08J8 is proved at and read
as a bijection rather than as an isomorphism of abelian groups. -/
abbrev tensorHomBijection
    (A B C : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)) :
    (A ⟶ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).obj C) ≃
      ((internalHomTensorUncurried Z).obj (A, B) ⟶ C) :=
  (RingedSite.derivedCurryHomEquiv (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C).toEquiv

/-- **Tag 08J8 in the target variable, read on a ringed space.**  This is
`AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_naturality_target` at
`DCAG.SheafOfModules.ringedSite Z.sheaf`, with the derived internal hom written as
`DCAG.SheafOfModules.derivedSheafHom Z.sheaf` rather than as the site's own
`derivedSheafHomBifunctor`.  The two are the same bifunctor, and `convert … using 1` settles the
difference argument by argument; see the implementation notes of this file. -/
theorem derivedCurryHomEquiv_naturality_target_ringedSpace
    (A B : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z))
    {C C' : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)}
    (φ : C ⟶ C')
    (ψ : A ⟶ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).obj C) :
    RingedSite.derivedCurryHomEquiv (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C'
        (ψ ≫ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).map φ) =
      RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C ψ ≫ φ := by
  convert RingedSite.derivedCurryHomEquiv_naturality_target
    (DCAG.SheafOfModules.ringedSite Z.sheaf) φ ψ using 1

/-- `derivedCurryHomEquiv_naturality_target_ringedSpace` with the additive equivalence of Tag 08DI
read as a bijection, which is the shape `CurriedTargetNatural` is stated at.

The coercion is traded at each end by `AddEquiv.coe_toEquiv` applied at its argument, exactly as
on `derivedCurryHomEquiv_dinaturality_uncurried_toEquiv`: the unapplied equality of the two
coercions costs nothing, whereas asking for the applied equality by `rfl` exceeds the elaborator's
recursion depth. -/
theorem derivedCurryHomEquiv_naturality_target_ringedSpace_toEquiv
    (A B : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z))
    {C C' : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z)}
    (φ : C ⟶ C')
    (ψ : A ⟶ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).obj C) :
    (RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C').toEquiv
        (ψ ≫ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).map φ) =
      (RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C).toEquiv ψ ≫ φ :=
  (congrFun (AddEquiv.coe_toEquiv (RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C'))
      (ψ ≫ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).map φ)).trans
    ((derivedCurryHomEquiv_naturality_target_ringedSpace Z A B φ ψ).trans
      (congrArg (· ≫ φ)
        (congrFun (AddEquiv.coe_toEquiv (RingedSite.derivedCurryHomEquiv
          (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C)) ψ).symm))

/-- **Tag 08J8 in the target variable.**  This is
`AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_naturality_target` read at the opens site; no
tensor product occurs in the identity, only in the type of its two sides. -/
theorem curriedTargetNatural_ringedSpace :
    CurriedTargetNatural (DCAG.SheafOfModules.derivedSheafHom Z.sheaf)
      (internalHomTensorUncurried Z) (tensorHomBijection Z) := by
  intro A B C C' φ ψ
  convert derivedCurryHomEquiv_naturality_target_ringedSpace_toEquiv Z A B φ ψ using 1

end DCAG.Cohomology.DerivedInternalHomPullback

end
