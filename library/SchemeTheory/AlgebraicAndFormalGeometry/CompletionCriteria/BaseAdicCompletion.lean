/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionCriteria/BaseAdicCompletion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import Preliminaries.SheavesOfModules.Bridge.SchemeBridge
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Images
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.CoherentAdicSystem.Equivalence
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.RestrictOpen
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.DerivedPushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImageQcqs.Qcqs
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerAnnihilation
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import Preliminaries.SheavesOfModules.Coherent
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.CommutativeAlgebra.Noetherian.ArtinRees
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.Cokernel
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.Adjunction
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.PowerAnnihilated
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.Transfer
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.PullbackIdealPower
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Filtration
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Preliminaries.CommutativeAlgebra.Flat.ShortExact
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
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
public import SchemeTheory.MoreOnMorphisms.DeformationFiniteOrder.Diagram
public import SchemeTheory.MoreOnMorphisms.Flatness.ThickeningBaseChange
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import SchemeTheory.Divisors.InvertiblePullbackFlat.Stalks
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterion
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import SchemeTheory.MorphismsOfSchemes.Unramified.FiberCriterion
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.Schemes.IdealSheafComapMul
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.Schemes.Affine.Functoriality
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.PropertiesOfSchemes.CoherentTFAE.Local
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasicoherentSubobjectGluing.FiniteTypeCover
public import SchemeTheory.PropertiesOfSchemes.FormalGeometry.CompletionCriteria.OpenExtension
public import SchemeTheory.CohomologyOfSchemes.PushforwardCoherent
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerSupport
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Finiteness
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# Algebraization is detected after adically completing the base

Let `A` be a Noetherian ring with ideals `I ⊆ 𝔞`, let `X = Spec A`, `Y = V(I)` and
`U = X ∖ V(𝔞)`. Write `A'`, `I'`, `𝔞'` for the `I`-adic completions of `A`, `I`, `𝔞`, and set
`X' = Spec A'` and `U' = X' ∖ V(𝔞')`. A coherent `I`-adic system `(F_n)` on `U` extends to a
coherent `I`-adic system on `X` if and only if its pullback to `U'` is the completion of a
coherent `𝒪_{U'}`-module.

The map `A → A'` is flat and induces an isomorphism `A/I → A'/I'`, so `X' ⟶ X` is flat and
carries `Y' = V(I')` isomorphically onto `Y`; the same then holds for `U' ⟶ U` and
`U' ∩ Y' ⟶ U ∩ Y`. Hence the pullback functors `Coh(X, I𝒪_X) ⟶ Coh(X', I𝒪_{X'})` and
`Coh(U, I𝒪_U) ⟶ Coh(U', I𝒪_{U'})` are both equivalences, and the square they form with the two
restriction functors commutes. Extendability is therefore the same question over `A` and over
`A'`, and over `A'` the base is `I`-adically complete, where extendability is exactly membership
in the essential image of the completion functor.

## Main results

* `AlgebraicGeometry.Scheme.Opens.isNoetherian` — an open subscheme of a Noetherian scheme is
  Noetherian.

## Implementation notes

The open `U'` is presented as the inverse image `completionMap S ⁻¹ᵁ S.U`, which
`completedSituation_U_eq_preimage` identifies with the complement of `V(𝔞')`; the induced
morphism `U' ⟶ U` is the restriction `completionMap S ∣_ S.U`. That the pullback is a completion
is expressed as membership in the essential image of the completion functor on `U'`, the spelling
used for the companion conditions of Stacks 0EIL.

The fibre product of `X' ⟶ X` with `Y ⟶ X` is computed as `Spec` of
`A' ⊗_A A/I ≅ A'/I'`, and the two projections out of it are identified with the closed immersion
`Y' ⟶ X'` and with the isomorphism `Y' ≅ Y`.

## References

* [Stacks Project, Tag 0EIN](https://stacks.math.columbia.edu/tag/0EIN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

universe u

namespace AlgebraicGeometry

/-- An open subscheme of a Noetherian scheme is Noetherian. -/
public instance Scheme.Opens.isNoetherian {X : Scheme.{u}} [IsNoetherian X] (U : X.Opens) :
    IsNoetherian U.toScheme := by
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    TopologicalSpace.NoetherianSpace.set (U : Set X)
  exact ⟨⟩

end AlgebraicGeometry

end
