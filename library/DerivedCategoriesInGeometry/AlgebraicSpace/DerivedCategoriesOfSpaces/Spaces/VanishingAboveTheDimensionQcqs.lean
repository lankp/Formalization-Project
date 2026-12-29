/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/VanishingAboveTheDimensionQcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleSectionsWithSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionModulePushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisRightDerived
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.DerivedCategories.RightDerivedCoEdge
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
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.Categories.Abelian.InjectiveResolution.DescHomotopy
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.VanishingAboveTheDimensionInduction
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.EtaleCohomology.CechComparison.QuasiCoherentAffineAcyclicity
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Sheafify
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import SchemeTheory.EtaleCohomology.CechComparison.SmallEtaleHigherDirectImageVanishing
public import SchemeTheory.EtaleCohomology.EtaleZariskiCohomology
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.PushforwardCohomologyCollapse
public import SchemeTheory.PropertiesOfSchemes.Constructible
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import Preliminaries.SitesAndSheaves.GlobalSections.CohomologyAtTheTerminalObject
public import Preliminaries.CohomologyOfSheaves.Vanishing.SpectralSpaces

/-!
# Vanishing above the dimension on a quasi-compact quasi-separated algebraic space

Stacks 0A4R is the statement that on a quasi-compact quasi-separated algebraic space `X` of
dimension at most `d` the cohomology of a quasi-coherent module vanishes above degree `d`
(clause (1)), that the restriction map in degree `d` to a quasi-compact open subspace is onto
(clause (2)), and that the cohomology with support in a closed subspace with quasi-compact
complement vanishes above degree `d` (clause (3)).  This file states the three clauses.

The quasi-coherence hypothesis is load-bearing: the abelian-sheaf reading of clause (1) is
false.  Take `X = Spec ℝ` and `ℱ = ℤ/2` on `X_étale`.  Then `dim X = 0`, while
`H^q(X_étale, ℤ/2) = H^q(Gal(ℂ/ℝ), ℤ/2) = ℤ/2` is nonzero for every `q > 0`.

## Main results

* `AlgebraicGeometry.Space.isZero_rightDerived_globalSectionsFunctor_of_dimension_le` is
  **Stacks 0A4R, clause (1)**: for a quasi-compact quasi-separated algebraic space `X` with
  `dim X ≤ d` and a quasi-coherent `𝒪_X`-module `F`, `Hᑫ(X, F) = 0` for every `q > d`.
* `AlgebraicGeometry.Space.isEmpty_points_of_dimension_le_bot`: a quasi-separated algebraic
  space of dimension `⊥` has no points.

## Implementation notes

The cohomology of a module on an algebraic space is the right derived functor of global
sections on the small étale site, with values in modules over the global functions; this is
the spelling of
`AlgebraicGeometry.Space.isZero_rightDerived_globalSectionsFunctor_of_isAffineSpace` and of
Stacks 0D2U.  The proof of clause (1) is not the source's: instead of the stratification of a
decent space and the excision of Stacks 0A4P it runs the induction principle of Stacks 08GP
along elementary distinguished squares, with the Mayer–Vietoris sequence of Stacks 08GW; see
`CohomologyOfAlgebraicSpaces/Spaces/VanishingAboveTheDimensionInduction.lean`.  The inputs
are the same: the Zariski vanishing of Stacks 0A3G on quasi-compact opens of affine schemes,
and the invariance of the dimension under étale morphisms.

The dimension bound `d` lives in `WithBot ℕ∞`, where `AlgebraicGeometry.Space.dimension` takes
its values; this covers every integer `d` of the source, a negative bound forcing `X` to be
empty.  In clause (2) the bound is a natural number, `H^d` being indexed by `ℕ`.

Clauses (2) and (3) take the open subspace `U` (in clause (3), the complement of `Z`) as an
open immersion `j : U ⟶ X` from a quasi-compact algebraic space; the restriction map is
`AlgebraicGeometry.Space.cohomologyRestriction`, and `H^q_Z(X, -)` is the right derived functor
of `Γ_Z(X, -) = Ker(Γ(X, -) ⟶ Γ(U, (-)|_U))`,
`AlgebraicGeometry.Space.globalSectionsAbRestrictionKer`, both valued in abelian groups.
Clause (2) is proved along elementary distinguished squares
(`StacksFrontier/AlgebraicGeometry/Spaces/SurjectiveRestrictionTopDegree.lean`), and clause (3)
from (1) and (2) by the long exact sequence of the pair, as in the source.

## References

* [Stacks Project, Tag 04N6](https://stacks.math.columbia.edu/tag/04N6)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 08GW](https://stacks.math.columbia.edu/tag/08GW)
* [Stacks Project, Tag 0A3G](https://stacks.math.columbia.edu/tag/0A3G)
* [Stacks Project, Tag 0A4J](https://stacks.math.columbia.edu/tag/0A4J)
* [Stacks Project, Tag 0A4R](https://stacks.math.columbia.edu/tag/0A4R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace Space

attribute [local instance] pointTopology

/-! ### Clause (1) for a quasi-compact quasi-separated algebraic space -/

/-- An algebraic space whose dimension is `⊥` has no points: by Stacks 0A4J its dimension is
the Krull dimension of its point space, which is at least `0` on a nonempty space. -/
theorem isEmpty_points_of_dimension_le_bot (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (hqs : IsAbsolutelyQuasiSeparated B S hS B.contains_terminal X)
    (hdim : dimension B S hS X hX ≤ ⊥) : IsEmpty (points B S hS X) := by
  refine ⟨fun x => ?_⟩
  have hk : topologicalKrullDim (points B S hS X) ≤ ⊥ := by
    rw [topologicalKrullDim_points_eq_dimension_of_isDecentSpace B S hS hX
      (isDecentSpace_of_isAbsolutelyQuasiSeparated B S hS X hX hqs)]
    exact hdim
  have : Nonempty (TopologicalSpace.IrreducibleCloseds (points B S hS X)) :=
    ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have h0 : (0 : WithBot ℕ∞) ≤ ⊥ := Order.krullDim_nonneg.trans hk
  simp at h0

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules

open DCAG.Cohomology.SiteModules in
/-- **Stacks 0A4R, clause (1).**  Let `S` be a scheme and `X` a quasi-compact quasi-separated
algebraic space over `S` with `dim X ≤ d`, and let `F` be a quasi-coherent `𝒪_X`-module.  Then
`Hᑫ(X, F) = 0` for every `q > d`.

The dimension bound `d` ranges over `WithBot ℕ∞`, where the dimension of an algebraic space
lives, so it covers every integer of the source: for `d = ⊤` there is nothing to prove, and a
negative `d` (in particular `d = ⊥`) forces `X` to have no points, so that every module on `X`
is zero.  For a natural number `d` this is the induction of Stacks 08GP along elementary
distinguished squares,
`AlgebraicGeometry.Space.isZero_rightDerived_globalSectionsAb_of_dimension_le`; the
cohomology is that of the module over the global functions, and it vanishes exactly when the
underlying abelian group does. -/
@[stacks 0A4R "part (1)"]
theorem isZero_rightDerived_globalSectionsFunctor_of_dimension_le (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS B.contains_terminal X.1) (d : WithBot ℕ∞)
    (hdim : dimension B S hS X.1 X.2 ≤ d) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (q : ℕ) (hq : d < q) :
    IsZero (((globalSectionsFunctor.{u + 1, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived q).obj F) := by
  rw [← isZero_rightDerived_globalSectionsAb_iff]
  induction d using WithBot.recBotCoe with
  | bot =>
    exact isZero_rightDerived_globalSectionsAb_of_isEmpty_points B S hS X
      (isEmpty_points_of_dimension_le_bot B S hS X.1 X.2 hXqs hdim) F q
  | coe e =>
    induction e using WithTop.recTopCoe with
    | top => exact absurd hq (not_lt.2 (by exact_mod_cast le_top))
    | coe n =>
      exact isZero_rightDerived_globalSectionsAb_of_dimension_le B S hS n X hXqc hXqs hdim F hF q
        (by exact_mod_cast (WithBot.coe_lt_coe.1 hq : (n : ℕ∞) < q))

end Space

end AlgebraicGeometry

end
