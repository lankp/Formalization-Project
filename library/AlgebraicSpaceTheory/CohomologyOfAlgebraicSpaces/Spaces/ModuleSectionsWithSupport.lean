/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleSectionsWithSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedFunctorLongExactVanishing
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
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisShortExact
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisStalkDegeneracies
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.VanishingAboveTheDimensionInduction

/-!
# Sections with support and cohomology with support, for modules on algebraic spaces

Let `X` be an algebraic space over a scheme `S`, `U ⊆ X` an open subspace and `Z = X ∖ U`.
For a sheaf of `𝒪_X`-modules `F` the sections with support in `Z` are the global sections
killed by restriction to `U`,

`Γ_Z(X, F) = Ker(Γ(X, F) ⟶ Γ(U, F|_U))`,

and the cohomology with support in `Z`, `H^q_Z(X, F)`, is the `q`-th right derived functor of
`Γ_Z(X, -)` on `𝒪_X`-modules (Stacks 0A4L, in the setting of modules).

On an injective module `I` restriction `Γ(X, I) ⟶ Γ(U, I|_U)` is onto, so
`0 ⟶ Γ_Z(X, -) ⟶ Γ(X, -) ⟶ Γ(U, (-)|_U) ⟶ 0` is short exact on injectives and gives the long
exact sequence of the pair
`⋯ ⟶ H^q_Z(X, F) ⟶ H^q(X, F) ⟶ H^q(U, F) ⟶ H^{q+1}_Z(X, F) ⟶ ⋯`.

The surjectivity on injectives is formal from one geometric input.  Global sections are maps
out of the structure sheaf `𝒪_X`, and restriction to `U` has a left adjoint `j_!`, extension by
zero; then `Γ(X, I) ⟶ Γ(U, I)` is precomposition with the counit `j_!(𝒪_X|_U) ⟶ 𝒪_X`, onto for
`I` injective as soon as that counit is a monomorphism
(`CategoryTheory.Adjunction.exists_comp_unit_app_eq_of_mono_counit`).  The counit is a
monomorphism because it is so on stalks at geometric points: an isomorphism over `U`, and with
vanishing source off `U`.

## Implementation notes

The open subspace is given by an open immersion `j : U ⟶ X`, `Z` being the complement of its
image.  Its image is presented, through `AlgebraicGeometry.Space.edsOpen`, as the open part
of the elementary distinguished square `(j(U) ⊆ X, X ⟶ X)`
(`AlgebraicGeometry.Space.isElementaryDistinguishedSquare_top`), where the stalks of extension
by zero are computed (`AlgebraicGeometry.Space.isIso_edsModuleStalk_edsOpen_counit_of_mem` and
`AlgebraicGeometry.Space.isZero_edsModuleStalk_edsOpen_shriek_of_notMem`).

The same groups for abelian sheaves at the coefficient universe `u + 1`, defined through
supports of sections, are `AlgebraicGeometry.Space.globalSectionsWithSupport` and
`AlgebraicGeometry.Space.cohomologyWithSupport`; the functors here are on `𝒪_X`-modules.

## References

* [Stacks Project, Tag 0A4L](https://stacks.math.columbia.edu/tag/0A4L)
* [Stacks Project, Tag 0A4R](https://stacks.math.columbia.edu/tag/0A4R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules
  etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback
  smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Restriction along an arbitrary open immersion -/

/-- An open subspace `U` of `X` and the identity of `X` form an elementary distinguished
square. -/
theorem isElementaryDistinguishedSquare_top {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {U : Subfunctor X} (hU : IsOpenSubspace B S hS U) :
    IsElementaryDistinguishedSquare B S hS hX U (⊤ : Subfunctor X).ι :=
  isElementaryDistinguishedSquare_of_compl_subset B S hS hX U hU (isOpenSubspace_top hX).1 _
    (isOpenSubspace_top hX).2 fun x _ => pointsMap_surjective_of_isIso B S hS _ x

end AlgebraicGeometry.Space

end
