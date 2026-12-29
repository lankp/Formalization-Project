/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/CechVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.Resolution.NatIntBridge
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Preliminaries.DerivedCategories.CartanEilenbergResolutions.Basic
public import Mathlib.CategoryTheory.Abelian.Exact
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Filtration
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproducts
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.GuitartExact.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.GuitartExact.KanExtension
public import Mathlib.CategoryTheory.GuitartExact.Opposite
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
public import Preliminaries.SitesAndSheaves.Continuous
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Subterminal
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend

/-!
# Vanishing of sheaf cohomology read off the Čech complex

For a covering of an open subset of a scheme all of whose nonempty finite intersections are
affine opens, and a quasi-coherent module, the cohomology over that open vanishes in a degree
exactly when the homology of the *explicit* Čech cochain complex of the covering vanishes in
that degree.

This is the vanishing form of [Stacks, Tag 01XD], which
`DCAG.Cohomology.Affine.isIso_cechCohomologyToCohomology_of_isAffineOpen` states for the
comparison map of [Stacks, Tag 01EQ]. Its source and target are objects of the bounded-below
derived category: Čech cohomology appears as `H^p` of `DerivedCategory.Plus.Q` of the
extended-by-zero Čech complex, and sheaf cohomology as `H^p` of the derived global sections
`RΓ(U, -)`. Here the first is translated to the homology of the Čech complex and the second to
`Hgroup`, the right derived functor of module-valued sections.

## Main definitions

* `DCAG.Cohomology.CechVanishing.cechPlusHomologyIso`: the Čech cohomology of the covering, as
  the comparison of [Stacks, Tag 01EQ] presents it, is the homology of the Čech cochain complex
  of [Stacks, Tag 01EP].

## Implementation notes

**The two translations.** On the sheaf-cohomology side the bridge is already in the library and
is general: `DCAG.DerivedIndexing.rightDerivedIso` identifies
`H^p ∘ RF ∘ (-[0])` with the classical `Rᵖ F` for any additive functor out of an abelian
category with enough injectives, and `RΓ(U, -)` of [Stacks, Tag 01EQ] is by definition the first
of those at `F = SheafOfModules.evaluation`. On the Čech side the bridge is
`DerivedCategory.homologyFunctorFactors` followed by
`HomologicalComplex.extendHomologyIso`, because the complex fed to the derived category is the
extension by zero along `ComplexShape.embeddingUpNat` of the `ℕ`-indexed Čech complex, and
extension by zero does not change homology in the degrees it covers.

**The `Hgroup` translation.** The classical right derived functor of
`SheafOfModules.evaluation` vanishes exactly when `Hgroup` does, by
`DCAG.Cohomology.CechAcyclic.isZero_rightDerived_evaluation_iff_isZero_Hgroup`.

**No `rw` is used to compose the four steps.** The `Hgroup` translation is stated for a sheaf of
rings on an arbitrary topological space, and rewriting with it against a goal mentioning
`X.ringCatSheaf` fails: the `TopologicalSpace` instance on `↥X` and the one carried by
`X.toPresheafedSpace` are not syntactically equal, and `rw` reports a pattern mismatch with an
application type error underneath. The four `Iff`s are therefore composed in term mode with
`Iff.trans`, which forms no rewrite motive.

## References

* [Stacks Project, Tag 01EP](https://stacks.math.columbia.edu/tag/01EP)
* [Stacks Project, Tag 01EQ](https://stacks.math.columbia.edu/tag/01EQ)
* [Stacks Project, Tag 01XD](https://stacks.math.columbia.edu/tag/01XD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.CechSheaf DCAG.Cohomology.CechDerived

universe u

namespace DCAG.Cohomology.CechVanishing

attribute [local instance] HasDerivedCategory.standard

section Translation

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} R)]

/-- **Čech cohomology as presented by [Stacks, Tag 01EQ] is the homology of the Čech cochain
complex of [Stacks, Tag 01EP].** The complex handed to the derived category is the extension by
zero of the `ℕ`-indexed Čech complex along `ComplexShape.embeddingUpNat`, so the identification
is the derived-category homology factorisation followed by
`HomologicalComplex.extendHomologyIso`. -/
public noncomputable def cechPlusHomologyIso (U : Opens X) {I : Type u} (Ui : I → Opens X)
    (hU : U = ⨆ i, Ui i) (F : SheafOfModules.{u} R) (p : ℕ) :
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} (SectionRing R U)) (p : ℤ)).obj
        (DerivedCategory.Plus.Q.obj ((cechComplexPlusFunctor R U Ui hU).obj F)) ≅
      (cechComplex.{u, u, u, u} U Ui hU F).homology p :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (SectionRing R U)) (p : ℤ)).app
      ((cechComplexIntFunctor R U Ui hU).obj F) ≪≫
    HomologicalComplex.extendHomologyIso (cechComplex.{u, u, u, u} U Ui hU F)
      ComplexShape.embeddingUpNat (j := p) (j' := (p : ℤ)) (by simp)

end Translation

end DCAG.Cohomology.CechVanishing

end
