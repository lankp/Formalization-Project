/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RationalEquivalence/FlatPullbackPrincipalDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.Varieties.Defs.Fibre
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.MorphismsOfSchemes.F6Rank128.FiberDimension
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import Mathlib.Data.ENat.BigOperators
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Length
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Module.LocalizedModule.Exact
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Homology.HomologySequence
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.Divisors.Chow.ZeroSchemePullback.ZeroSchemeIdeal
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.LocalEquation
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.Chow.ZeroSchemePullback.Factorization
public import SchemeTheory.Divisors.RegularImmersion.FlatAtDivisor
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.SheavesOfModules.StalkTensorRing
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Flat pullback of a principal divisor

Let `C = (S, δ)` be the base situation of chapter 42 of the Stacks Project, let `X` and `Y` be
schemes locally of finite type over `S` with `Y` integral of delta-dimension `k`, and let
`f : X ⟶ Y` be flat of constant relative dimension `r`. For a nonzero rational function `g` on
`Y` the flat pullback of the principal divisor of `g` is

  `f^* div_Y(g) = ∑_j n_j i_{j,*} div_{X_j}(g ∘ f|_{X_j})`

as `(k + r - 1)`-cycles on `X`, where the sum runs over the irreducible components `X_j` of `X`
taken with their reduced structure, `i_j : X_j ⟶ X` is the inclusion and `n_j` is the
multiplicity of `X_j` in `X`.

## Implementation notes

The formula is stated coefficientwise, because the irreducible components of a locally
Noetherian scheme need not form a finite set, so neither side is a finite sum of cycles; at a
fixed point of `X` only finitely many components contribute and the right hand side is a locally
finite sum.

A reduced irreducible component is written `DCAG.Chow.integralComponentAt` of its generic
point, which is the repository's name for the reduced induced structure on the closure of a
point; `DCAG.Chow.integralComponentAt_genericPoint_eq_vanishingIdeal` identifies it with the
vanishing ideal sheaf of the component as a closed subset. That each such component is integral,
dominates `Y` and has delta-dimension `k + r` are consequences of flatness rather than extra
hypotheses, and they appear in the statement as the named lemmas
`DCAG.Chow.isIntegral_integralComponentAt`,
`DCAG.Chow.isDominant_subschemeι_integralComponentAt_comp` and
`DCAG.Chow.schemeDeltaDimension_integralComponentAt_comp` rather than as assumptions.

The proof follows the source and splits into three cases at a point `x` of `X`. Away from
relative dimension `k + r - 1` both sides vanish, because both are `(k + r - 1)`-cycles. If `x`
lies over the generic point of `Y` both sides vanish again, since `g` is a unit in the local
ring there. Otherwise write `A = 𝒪_{Y, f x}` and `B = 𝒪_{X, x}`; then `A → B` is a flat local
homomorphism of Noetherian local rings, `A` is a one-dimensional domain, `B` is
one-dimensional, and writing `g = a / b` the identity to be proved becomes

  `length_A(A/aA) · length_B(B/m_A B) = ∑_i length_{B/q_i}(B/(a, q_i)) · length_{B_{q_i}}(B_{q_i})`

summed over the minimal primes `q_i` of `B`, and similarly for `b`. The left hand side is the
flat pullback coefficient, by the length formula of Stacks 02QG applied to the flat base change
`length_B(B/aB) = length_A(A/aA) · length_B(B/m_A B)`; the right hand side is the sum over the
components of `X` through `x`, which correspond one-to-one with the minimal primes of `B`.

## References

* [Stacks Project, Tag 0EPH](https://stacks.math.columbia.edu/tag/0EPH)
* [Stacks Project, Tag 02QG](https://stacks.math.columbia.edu/tag/02QG)
* [Stacks Project, Tag 02QL](https://stacks.math.columbia.edu/tag/02QL)
* [Stacks Project, Tag 02QP](https://stacks.math.columbia.edu/tag/02QP)
* [Stacks Project, Tag 02QT](https://stacks.math.columbia.edu/tag/02QT)
* [Stacks Project, Tag 02QU](https://stacks.math.columbia.edu/tag/02QU)
* [Stacks Project, Tag 02R4](https://stacks.math.columbia.edu/tag/02R4)
* [Stacks Project, Tag 02R8](https://stacks.math.columbia.edu/tag/02R8)
* [Stacks Project, Tag 02RB](https://stacks.math.columbia.edu/tag/02RB)
* [Stacks Project, Tag 02RO](https://stacks.math.columbia.edu/tag/02RO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace

universe u

namespace AlgebraicGeometry.IdealSheafData

/-! ### Stalks of ideal sheaves -/

/-- The kernel of the stalk map of the closed immersion of the subscheme cut out by an ideal
sheaf is the stalk of that ideal sheaf. -/
theorem ker_stalkMap_subschemeι_eq_stalk {X : Scheme.{u}} (I : X.IdealSheafData)
    (ξ : I.subscheme) :
    RingHom.ker (I.subschemeι.stalkMap ξ).hom = stalk I (I.subschemeι.base ξ) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hξU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (I.subschemeι.base ξ)) isOpen_univ
  rw [← stalk_ker_eq_of_affine_target I.subschemeι ξ U hU hξU, I.ker_subschemeι]

end AlgebraicGeometry.IdealSheafData

namespace DCAG.Chow

/-! ### Orders of vanishing as colength differences -/

/-- **Stacks 02JU.** The function-field map of a dominant morphism of integral schemes is
compatible with the stalk maps: a germ at a point is carried to the germ of its image. -/
theorem algebraMap_functionField_stalkMap {T Y : Scheme.{u}} [IsIntegral T] [IsIntegral Y]
    (h : T ⟶ Y) [IsDominant h] (z : T) (v : Y.presheaf.stalk (h.base z)) :
    algebraMap (T.presheaf.stalk z) T.functionField ((h.stalkMap z).hom v) =
      dominantFunctionFieldMap h
        (algebraMap (Y.presheaf.stalk (h.base z)) Y.functionField v) := by
  have hgen : h.base (genericPoint T) = genericPoint Y :=
    ((tfae_isDominant_of_isIntegral h).out 1 2).mp (inferInstance : IsDominant h)
  have hsp : genericPoint T ⤳ z := genericPoint_specializes z
  have hspY : h.base (genericPoint T) ⤳ h.base z := h.base.hom.map_specializes hsp
  have hcongr : Y.presheaf.stalkSpecializes (genericPoint_specializes (h.base z)) ≫
      eqToHom (congrArg Y.presheaf.stalk hgen.symm) =
      Y.presheaf.stalkSpecializes hspY := by
    rw [← stalkCongr_eq_eqToHom hgen.symm, TopCat.Presheaf.stalkCongr_hom]
    exact Y.presheaf.stalkSpecializes_comp _ _
  have hnat := Scheme.Hom.stalkSpecializes_stalkMap h (genericPoint T) z hsp
  have hmor : h.stalkMap z ≫ T.presheaf.stalkSpecializes hsp =
      Y.presheaf.stalkSpecializes (genericPoint_specializes (h.base z)) ≫
        eqToHom (congrArg Y.presheaf.stalk hgen.symm) ≫ h.stalkMap (genericPoint T) := by
    rw [← hnat, ← Category.assoc, hcongr]
  have hfield : dominantFunctionFieldMap h =
      (eqToHom (congrArg Y.presheaf.stalk hgen.symm) ≫ h.stalkMap (genericPoint T)).hom := by
    rw [dominantFunctionFieldMap, stalkMap_eqToHom_eq_cast h (genericPoint T) _ hgen]
  rw [hfield]
  exact congrArg (fun m : Y.presheaf.stalk (h.base z) ⟶ T.functionField ↦ m.hom v) hmor

end DCAG.Chow

end
