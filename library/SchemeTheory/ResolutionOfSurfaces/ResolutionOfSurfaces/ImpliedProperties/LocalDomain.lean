/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/ImpliedProperties/LocalDomain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Descent.QuasiAffineFlatBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Preliminaries.SetTheory.Pullback
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.CommutativeAlgebra.Localization.AtPrimeQuotient
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.RegularRing.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Devissage
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.GenericFlatness
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Cotangent
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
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
public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.CommutativeAlgebra.Depth.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Preliminaries.CommutativeAlgebra.Serre.FlatAscent
public import Preliminaries.CommutativeAlgebra.Depth.RingEquiv
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import Preliminaries.Topology.Noetherian.QuasiCompactLocally

/-!
# Consequences of a regular alteration of a local Noetherian domain

Let `(A, 𝔪)` be a Noetherian local domain and suppose that `Spec A` admits an alteration
`f : X ⟶ Spec A` with `X` regular. Then

1. `A` is regular after inverting one nonzero element;
2. the integral closure `B` of `A` in its fraction field is a finite `A`-module;
3. the completion of `B` along the ideal generated by `𝔪` is a normal ring;
4. the generic formal fibre `Aˆ ⊗_A Frac(A)` of `A` is regular.

Part (1) is [Stacks, Tag 0BGG] applied at the generic point: the dense regular open it produces
contains a nonempty basic open `D(a)`, whose ring of sections is `A_a`.

For part (2) put `C = Γ(X, 𝒪_X)`. Properness of `f` makes `C` a finite `A`-module, regularity of
`X` makes it an integrally closed domain, and dominance of `f` makes `A → C` injective; the
integral closure `B` of `A` in `Frac(A)` therefore maps injectively into `C` and is a submodule
of a finite module over the Noetherian ring `A`.

Part (3) is [Stacks, Tag 0BGH] for `B ⊆ C`: it reduces normality of `Bˆ` to normality of `Cˆ`.
Base change along the flat morphism `Spec Aˆ ⟶ Spec A` keeps `X` regular by
[Stacks, Tag 0BG6], hence normal, and the global sections of a quasi-compact normal scheme are a
normal ring because such a scheme is a finite coproduct of normal integral schemes
([Stacks, Tag 0357]). Flat base change in degree zero ([Stacks, Tag 02KH]) identifies those
global sections with `Aˆ ⊗_A C`, which `ofTensorProductAlgEquiv` identifies with `Cˆ`.

For part (4) choose an affine open `U ⊆ X` containing the generic point and put `R = Γ(X, U)`.
The base change `Spec (R ⊗_A Aˆ)` is an open subscheme of the regular scheme
`X ×_{Spec A} Spec Aˆ`, so `Aˆ ⊗_A R` is a regular ring; inverting `A ∖ {0}` and descending
along the faithfully flat `Frac(A)`-algebra `Frac(A) ⊗_A R` gives regularity of `Aˆ ⊗_A Frac(A)`.

## Implementation notes

The integral closure of the source is `integralClosure A (FractionRing A)`, and the completion of
part (3) is taken along `(IsLocalRing.maximalIdeal A).map (algebraMap A _)`, matching the shape in
which [Stacks, Tag 0BGH] is stated. Normality of a ring is `IsNormalRing`, the prime-by-prime
form of [Stacks, Tag 00GV]. The generic formal fibre is `AdicCompletion 𝔪 A ⊗[A] FractionRing A`:
that tensor product is the localization of `Aˆ` at the image of `A ∖ {0}`, which is the ring of
the fibre of `Spec Aˆ ⟶ Spec A` over the generic point.

**All four parts are unconditional and all four carry the tag attribute**, each naming the part
it proves. Parts (2) and (3) go through
`AlgebraicGeometry.FiniteGlobalSectionsOfProper`, the degree-zero case of [Stacks, Tag 02O6] for
the structure sheaf; that proposition is proved by
`AlgebraicGeometry.finiteGlobalSectionsOfProper` in
`StacksFrontier/AlgebraicGeometry/ProperFiniteness/GlobalSectionsFinite.lean`, from the
hypothesis-free [Stacks, Tag 02O5] and [Stacks, Tag 02O6] of
`library/SchemeTheory/CohomologyOfSchemes/ProperCoherenceWitness/ChowStalk.lean`. The scheme-level
form of
part (2) — finiteness of the normalization, the first assertion of [Stacks, Tag 0BGG] — is
`AlgebraicGeometry.normalization_isFinite_of_regular_alteration` in
`StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/ImpliedProperties/FiniteNormalization.lean`,
and is unconditional for the same reason.

## References

* [Stacks Project, Tag 0BGI](https://stacks.math.columbia.edu/tag/0BGI)
* [Stacks Project, Tag 0BGG](https://stacks.math.columbia.edu/tag/0BGG)
* [Stacks Project, Tag 0BGH](https://stacks.math.columbia.edu/tag/0BGH)
* [Stacks Project, Tag 0BG6](https://stacks.math.columbia.edu/tag/0BG6)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 0357](https://stacks.math.columbia.edu/tag/0357)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct nonZeroDivisors

universe u

/-! ### Ring-theoretic preliminaries -/

namespace AlgebraicGeometry

/-! ### Geometric preliminaries -/

/-- Regularity of schemes transports along an isomorphism: the preimage of an affine open is an
affine open with isomorphic ring of sections. -/
theorem IsRegular.of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (hY : IsRegular Y) :
    IsRegular X := by
  intro x
  obtain ⟨U, hxU, hreg⟩ := hY (e.hom.base x)
  have hrange : U.1 ≤ e.hom.opensRange := fun y _ => ⟨e.inv.base y, by simp⟩
  have : IsIso (e.hom.app U.1) := e.hom.isIso_app U.1 hrange
  exact ⟨⟨e.hom ⁻¹ᵁ U.1, U.2.preimage_of_isIso e.hom⟩, hxU,
    IsRegularRing.of_ringEquiv (asIso (e.hom.app U.1)).commRingCatIsoToRingEquiv⟩

end AlgebraicGeometry

end
