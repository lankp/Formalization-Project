/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalSpace/CompletionMorphismsAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.ShrinkYoneda
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteTypeStackSmall
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SmallSite
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductInclusion
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentabilityCriteria
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Mathlib.CategoryTheory.Limits.Shapes.KernelPair
public import AlgebraicSpaceTheory.AlgebraizationOfFormalSpaces.Spaces.Modifications
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.OpenSubspaces
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import AlgebraicSpaceTheory.AlgebraizationOfFormalSpaces.FormalSpace.MorphismUniquenessAlongClosedSubset
public import SchemeTheory.Schemes.SpecQuotientInSite
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Monomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteObjectOfFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Cotangent
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotEquivMapPow
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.PrincipalLocalization
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.AdicCompletion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingModuleProperties.MonoidalStructure
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.SmulTopPow
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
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
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.AdicCompletion.OfTensorProductBijective
public import Preliminaries.CommutativeAlgebra.Flat.AdicFiltration
public import Preliminaries.CommutativeAlgebra.Flat.SliceNonZeroDivisor
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocus
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.CommutativeAlgebra.Etale.IndEtaleUniverse
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Jacobson.Ideal
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.FilteredColimits
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Unramified.Finite
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.CategoryTheory.Filtered.Connected
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Topology.Connected.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.SmulTop
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Preliminaries.MoreOnAlgebra.Derivation.Extension
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.Algebra.Homology.Double
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Algebra.Category.ModuleCat.Topology.Basic
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Extension.Generators
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotPow
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.SuccPred.Int
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.RingTheory.Noetherian.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.DerivedCategories.DerivedCategory.CanonicalDeltaFunctor
public import Mathlib.Algebra.Homology.Homotopy
public import Preliminaries.MoreOnAlgebra.Algebra.AdicTopology.Continuous
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Homeomorph.Quotient
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCriterion
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCompletionComparison
public import Preliminaries.MoreOnAlgebra.TopologicalRings.Completion
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.Topology.Algebra.Nonarchimedean.Completion
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Bases
public import Mathlib.Topology.Defs.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Exactness
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Algebra.Module.SnakeLemma
public import Preliminaries.CommutativeAlgebra.Noetherian.ArtinRees

/-!
# Morphisms of completions of affine Noetherian schemes

Let `S` be a scheme contained in a big fppf site `B`. For a morphism `g : V ⟶ X` of objects of
the site and a set `T` of points of `X`, write `g_{/T} : V_{/g⁻¹T} ⟶ X_{/T}` for the completion
`AlgebraicGeometry.Space.completionOverFunctor`. For Noetherian affine `X`, `X'`, `Y`, a closed
`T ⊆ |X|`, a morphism `f : X' ⟶ X` locally of finite type and étale over `X ∖ T`, and
`h : Y ⟶ X`, every morphism `α : Y_{/T} ⟶ X'_{/T}` over `X_{/T}` is `a_{/T} ∘ b_{/T}⁻¹` for an
étale `b : Y' ⟶ Y` of affine schemes with `b_{/T}` an isomorphism and a morphism `a : Y' ⟶ X'`
over `X`.

## References

* [Stacks Project, Tag 0AR3](https://stacks.math.columbia.edu/tag/0AR3)
* [Stacks Project, Tag 0AKJ](https://stacks.math.columbia.edu/tag/0AKJ)
* [Stacks Project, Tag 0GDB](https://stacks.math.columbia.edu/tag/0GDB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.FormalSpace

/-! ### Sections with point-set image in a closed subset -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Global sections and morphisms into affine schemes -/

/-- On global sections, `Spec.map φ ≫ Z.isoSpec.inv` is `φ` followed by the inverse of
`Γ(Spec R) ≅ R`. -/
theorem appTop_SpecMap_comp_isoSpec_inv {Z : Scheme.{u}} [IsAffine Z] {R : CommRingCat.{u}}
    (φ : Γ(Z, ⊤) ⟶ R) :
    (Spec.map φ ≫ Z.isoSpec.inv).appTop = φ ≫ (Scheme.ΓSpecIso R).inv := by
  have h1 : Z.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Z, ⊤)).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso Γ(Z, ⊤)).hom, Iso.inv_hom_id, ← Scheme.toSpecΓ_appTop,
      ← Scheme.Hom.comp_appTop]
    change (Z.isoSpec.hom ≫ Z.isoSpec.inv).appTop = _
    rw [Iso.hom_inv_id, Scheme.Hom.id_appTop]
  rw [Scheme.Hom.comp_appTop, h1, ← cancel_mono (Scheme.ΓSpecIso R).hom, Category.assoc,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

end AlgebraicGeometry.FormalSpace

end
