/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/BlowUpSquare/GraphConstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RankDecomposition
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.EffectiveCartier
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Mathlib
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.BoundedFreeComplex
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.ElementarySplitting
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.TrivialSummands
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.LocalRing
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.HomEquations
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.PrincipalNeighbourhood
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.MoreOnAlgebra.Matrix.MinorIdeal
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.DerivedCategories.QuasiIsoRoof
public import Preliminaries.CohomologyOfSheaves.Homology.StrictlyPerfectRestriction
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheafCohomology
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import SchemeTheory.Schemes.Modules.TildeExactness
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.RingTheory.LocalRing.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.OpcyclesFinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Retract
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Module.Equiv.Basic
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.Proj.LaurentAway
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.LinearAlgebra.Quotient.Basic
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeFiniteFree
public import Preliminaries.CohomologyOfSheaves.BoundedApproximation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalPerfectness
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.NestedRestriction
public import SchemeTheory.Schemes.Sheaves.Cohomology.StrictlyPerfect.AffineFiniteProjective
public import SchemeTheory.MoreOnFlatness.BlowUpSquare.GoodTripleLocallyFree
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.CartierCentre
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericBaseChange
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import SchemeTheory.LimitsOfSchemes.AffineBaseCohomology
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import SchemeTheory.MoreOnFlatness.SubschemeFinitePresentation
public import SchemeTheory.LimitsOfSchemes.IdealSheafFiniteType.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.ULift
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Support
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# The locus of isomorphy in Macpherson's graph construction

Let `X` be a scheme, let `E` be a perfect object of `D(𝒪_X)` and let `U ⊆ X` be the maximal
open subscheme over which the cohomology sheaves of `E` are locally free.  Write
`p : 𝐏¹_X ⟶ X` for the projection, `𝐀¹_X = D₊(T₀) ⊆ 𝐏¹_X` for the first standard affine chart
and `(𝐏¹_X)_∞ = V₊(T₀)` for the complementary effective Cartier divisor.  Then

`(𝐏¹_X, (𝐏¹_X)_∞, Lp^*E)`

is a triple as in Situation 0F8S, and Stacks tag 0F90 lists five properties of the morphism
`b : W ⟶ 𝐏¹_X` of tag 0GTY, of the divisor `W_∞ = b⁻¹((𝐏¹_X)_∞)` and of the object
`Q = Lη_ℐ Lb^*Lp^*E` of tag 0F8U attached to that triple.

The source's construction is the data `(S, p, U)` where `S` is a triple as in Situation 0F8S
whose scheme is `𝐏¹_X` and whose divisor is `(𝐏¹_X)_∞`, where `p : S.X ⟶ X` is the projection
and where `U ⊆ X` is the locally free locus of `E`.  The divisor being `(𝐏¹_X)_∞`, the chart
`𝐀¹_X` *is*
`AlgebraicGeometry.ComplexAndDivisorSituation.divisorComplement`, the complement of the support
of `S.D`, and `𝐏¹_U` is `p ⁻¹ᵁ U`.  Clause (1) of the tag therefore reads: `b` is an
isomorphism over the union of `p ⁻¹ᵁ U` with the divisor complement.  Its half over the divisor
complement is clause (1) of tag 0F9Y and is available outright from the universal property; its
half over the locally free locus is tag 0F8W.

This file supplies the geometry that tag 0F90 adds to the section it quotes: the passage from
isomorphy over each member of a family of open subschemes to isomorphy over their supremum, the
same passage for scheme-theoretic containment in a closed subscheme, and the combination of
the two halves of clause (1) over an arbitrary open subscheme of the locally free locus.

## Main results

* `AlgebraicGeometry.isIso_morphismRestrict_of_le` and
  `AlgebraicGeometry.isIso_morphismRestrict_iSup`: a morphism which is an isomorphism over an
  open subscheme is one over every smaller open subscheme, and a morphism which is an
  isomorphism over each member of a family of open subschemes is one over their supremum.

## The clauses of tag 0F90

This file carries no attribute for tag 0F90.  The triple `(𝐏¹_X, (𝐏¹_X)_∞, Lp^*E)` and the
clauses of the tag are in `StacksFrontier.AlgebraicGeometry.Flatness.BlowUpSquare.MacphersonGraph`;
clause (1) there is `isIso_resLE_sup_divisorComplement` below with `V = p ⁻¹ᵁ U`.

## Implementation notes

"Isomorphism over `V`" is `IsIso (b.resLE V (b ⁻¹ᵁ V) le_rfl)`, the spelling of
`StacksFrontier.AlgebraicGeometry.Flatness.BlowUpSquare.LocallyFreeLocus` and of
`StacksFrontier.AlgebraicGeometry.Flatness.BlowUpSquare.ModificationProperties`.  The two
restriction facts are proved in Mathlib's `f ∣_ V` spelling, where
`AlgebraicGeometry.IsZariskiLocalAtTarget.restrict` and `of_iSup_eq_top` apply directly and
`AlgebraicGeometry.morphismRestrictRestrict` identifies a double restriction with a single one,
and are then transported by `AlgebraicGeometry.Scheme.Hom.resLE_eq_morphismRestrict`.

The supremum statement is proved for an arbitrary family rather than for two opens, and the
two-open case is deduced by indexing over `Bool`; the source needs only the latter.

Scheme-theoretic containment of an open subscheme `V` in the closed subscheme cut out by an
ideal sheaf `J` is `J.comap V.ι = ⊥`, which is the spelling of tag 0GTZ in
`StacksFrontier.AlgebraicGeometry.Flatness.BlowUpSquare.GoodTripleSubscheme`.

## References

* [Stacks Project, Tag 0F90](https://stacks.math.columbia.edu/tag/0F90)
* [Stacks Project, Tag 0F8S](https://stacks.math.columbia.edu/tag/0F8S)
* [Stacks Project, Tag 0F8T](https://stacks.math.columbia.edu/tag/0F8T)
* [Stacks Project, Tag 0F8U](https://stacks.math.columbia.edu/tag/0F8U)
* [Stacks Project, Tag 0F8W](https://stacks.math.columbia.edu/tag/0F8W)
* [Stacks Project, Tag 0F8X](https://stacks.math.columbia.edu/tag/0F8X)
* [Stacks Project, Tag 0F9Y](https://stacks.math.columbia.edu/tag/0F9Y)
* [Stacks Project, Tag 0GTY](https://stacks.math.columbia.edu/tag/0GTY)
* [Stacks Project, Tag 0GTZ](https://stacks.math.columbia.edu/tag/0GTZ)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace StrictlyPerfect

universe u d

namespace AlgebraicGeometry

/-! ### Restriction of the locus over which a morphism is an isomorphism -/

/-- Restricting to `V` and then to the preimage of `V' ≤ V` is an isomorphism iff restricting to
`V'` is. -/
private theorem isIso_morphismRestrict_restrict_iff {X Y : Scheme.{u}} (b : X ⟶ Y)
    {V V' : Y.Opens} (h : V' ≤ V) : IsIso ((b ∣_ V) ∣_ (V.ι ⁻¹ᵁ V')) ↔ IsIso (b ∣_ V') := by
  have he : V.ι ''ᵁ (V.ι ⁻¹ᵁ V') = V' := by
    simp [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.2 h]
  have := (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict b V (V.ι ⁻¹ᵁ V'))
  rw [he] at this
  exact this

/-- A morphism which is an isomorphism over an open subscheme is an isomorphism over every
smaller open subscheme: restricting to `V` and then to the preimage of `V' ≤ V` is restricting
to `V'`, and being an isomorphism is preserved by restriction. -/
theorem isIso_morphismRestrict_of_le {X Y : Scheme.{u}} (b : X ⟶ Y) {V V' : Y.Opens}
    (h : V' ≤ V) (hV : IsIso (b ∣_ V)) : IsIso (b ∣_ V') :=
  (isIso_morphismRestrict_restrict_iff b h).1
    (IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) hV _)

end AlgebraicGeometry

end
