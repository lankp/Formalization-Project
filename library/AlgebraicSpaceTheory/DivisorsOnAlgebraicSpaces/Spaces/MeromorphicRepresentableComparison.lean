/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MeromorphicRepresentableComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.MeromorphicGenericPointDecomposition.Quasicoherent
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicQuasicoherent
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Globalization
public import SchemeTheory.MorphismsOfSchemes.AlgebraPullbackQcoh.BaseChangeIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Embedded
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Algebra.Category.Ring.Under.Property
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.FiniteType
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Preliminaries.CommutativeAlgebra.Flat.TorCriterion.Tor1Vanishing
public import Preliminaries.CommutativeAlgebra.Flat.TorCriterion.NilpotentIdeal
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
public import Mathlib.RingTheory.LocalRing.Pullback
public import Preliminaries.MoreOnAlgebra.FibreProduct
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.CategoricalPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.MoreOnAlgebra.MilnorPatching.Relative
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.CommutativeAlgebra.Flat.NonZeroDivisors
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalProperties.Submodule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Meromorphic functions on an algebraic space represented by a scheme

Let `X` be an algebraic space over `S` which is representable by a scheme `X₀`.  The sheaf of
meromorphic functions `𝒦_{X₀}` of the scheme is a quasi-coherent sheaf of `𝒪_{X₀}`-algebras, so
it is the pushforward of the structure sheaf of a scheme `Y` affine over `X₀`, and the rule
`U ↦ Γ(U ×_{X₀} Y, 𝒪)` is a presheaf of `𝒪_X`-algebras on the small étale site of `X` whose
sheafification is the quasi-coherent `𝒪_X`-algebra associated to `𝒦_{X₀}`.

## Main results

* `AlgebraicGeometry.Space.isEtaleChart_of_isIso`: an isomorphism onto a presheaf over `S` is an
  étale chart of it, so the representing scheme is an étale chart of `X`; hypotheses (a) and (b)
  of Stacks 0EN7 therefore hold on the representing scheme
  (`AlgebraicGeometry.Space.schemeWeaklyAssociatedPoints_representing_subset_genericPoints` and
  `AlgebraicGeometry.Space.finite_irreducibleComponents_representing`), which is what makes
  `𝒦_{X₀}` quasi-coherent.

## Implementation notes

The quasi-coherent algebra `𝒦_{X₀}` is presented through the anti-equivalence of Stacks 01SA
between schemes affine over `X₀` and quasi-coherent `𝒪_{X₀}`-algebras: writing
`Y = Spec_{X₀} 𝒦_{X₀}`, the sections `Γ(U ×_{X₀} Y, 𝒪)` of the associated algebra over a chart
`g : U ⟶ X₀` are the global functions on a fibre product, which by the base-change clause of
Stacks 01SA are the sections of `g^* 𝒦_{X₀}` over `U`, as in the construction of the étale sheaf
associated to a quasi-coherent module (Stacks 03DT).  The whole presheaf is the composite of a
single functor with `AlgebraicGeometry.Scheme.Γ`, and its restriction maps and structural map
come from the fibre-product functor and its first projection.

The comparison runs through
`AlgebraicGeometry.Space.iso_meromorphic_of_isLocalization_affineCharts`.  Over an affine étale
chart `U` the ring `Γ(U ×_{X₀} Y, 𝒪)` is the total ring of fractions of `𝒪_X(U)`: over a
principal open of `U` mapping into an affine open `V` of `X₀` it is
`Γ(U, D(r)) ⊗_{Γ(X₀, V)} Q(Γ(X₀, V))`, since `𝒦_{X₀}(V) = Q(Γ(X₀, V))` (Stacks 02OW), which is
the total ring of fractions of `Γ(U, D(r))` because `Γ(X₀, V) → Γ(U, D(r))` is étale (the
comparison of Stacks 0EN6), and total rings of fractions glue along a cover by principal opens
(`AlgebraicGeometry.isLocalization_appTop_of_isPullback_of_etale`).  The transported presheaf
therefore agrees on affine charts with the presheaf of sectionwise total fraction rings, which
is a sheaf there, so sheafification does not change its sections on affine charts
(`AlgebraicGeometry.Space.isIso_toSheafify_app_of_isAffine`), and the affine charts are cover
dense in the small étale site.

## References

* [Stacks Project, Tag 0EN7](https://stacks.math.columbia.edu/tag/0EN7)
* [Stacks Project, Tag 0EN6](https://stacks.math.columbia.edu/tag/0EN6)
* [Stacks Project, Tag 0EMF](https://stacks.math.columbia.edu/tag/0EMF)
* [Stacks Project, Tag 0BB1](https://stacks.math.columbia.edu/tag/0BB1)
* [Stacks Project, Tag 01SA](https://stacks.math.columbia.edu/tag/01SA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped nonZeroDivisors

universe u v w

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (T : BigFppfOver B S hS)

/-- **An isomorphism onto a presheaf over `S` is an étale chart of it.**  It is representable,
and every represented base change of it is an isomorphism of schemes, hence étale. -/
public theorem isEtaleChart_of_isIso {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : yoneda.obj T ⟶ F)
    [IsIso f] : IsEtaleChart B S hS F (CostructuredArrow.mk f) := by
  refine ⟨Functor.relativelyRepresentable.of_isIso yoneda f, ?_⟩
  intro a b g fst snd h
  have h' : IsPullback (g ≫ CategoryTheory.inv f) (𝟙 (yoneda.obj a)) f g :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  have _ : IsIso (yoneda.map snd) := by
    have h2 : IsIso ((h.isoIsPullback _ _ h').hom ≫ 𝟙 (yoneda.obj a)) := inferInstance
    rwa [h.isoIsPullback_hom_snd _ _ h'] at h2
  have _ : IsIso snd := isIso_of_reflects_iso snd yoneda
  have _ : IsIso ((BigFppfOver.toScheme B S hS).map snd) := inferInstance
  change Etale ((BigFppfOver.toScheme B S hS).map snd)
  infer_instance

end AlgebraicGeometry.Space

end
