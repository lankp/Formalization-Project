/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/NoDeformations/CaseIKernelVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernel
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.SpecFieldDerivedPullback
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalSurjectivity
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeLocallySurjective
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.Basic
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.StalkTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.TorOneAndSkyscraper
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.FlatIffTorOne
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Sites.LocalSite
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.DerivedTensorResidueFieldSkyscraper
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.ResidueFieldSkyscraperPushforward
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.ClosedImmersionPushforward
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import SchemeTheory.Descent.FpqcQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor
public import SchemeTheory.Schemes.Modules.TildeExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceStandard
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentStandardModel
public import Mathlib
public import Preliminaries.CommutativeAlgebra.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.Perfect.Lifting
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Composition
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Algebra.Module.StablyFree.Basic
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
public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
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
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Mathlib.Algebra.Polynomial.Div
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.CommutativeAlgebra.Module.Projective.Lifting
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDirectImage
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedTensorReseat
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaDerived
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
public import Preliminaries.SheavesOfModules.Skyscraper
public import Preliminaries.SheavesOfModules.StalkExactness
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero

/-!
# Case I of Stacks 0G0R: the kernel vanishes near a point off the diagonal

[Stacks, Tag 0G0R] runs over the closed points `z` of the fibre `Y_s ×_k Y_s` of `X ×_S Y ⟶ S`
and splits into two cases.  **Case I** is `z ∉ Δ_{Y_s/k}(Y_s)`, and the source's argument is the
chain

`K ⊗^𝐋_{𝒪_{X ×_S Y}} i_*𝒪_z = Li^*K ⊗^𝐋_{𝒪_{Y_s × Y_s}} 𝒪_z = 0`,

followed by [Stacks, Tag 0G03]: the vanishing of that derived tensor product produces an open
neighbourhood `U(z)` of `z` in `X ×_S Y` on which `K` vanishes.

This file supplies the *first* equality of that chain — the step the source writes down without
comment and which is where all the machinery sits — and then closes Case I by feeding the result
into [Stacks, Tag 0G03].  Nothing here is about the diagonal: the statements are about an
arbitrary closed immersion `i : Z ⟶ W` of schemes, which is what `i` is in the source
(`AlgebraicGeometry.isClosedImmersion_fibreSquareToProductComparison`).

## Main definitions

* `AlgebraicGeometry.derivedTensorSymmIso`: the symmetry `A ⊗^𝐋_𝒪 B ≅ B ⊗^𝐋_𝒪 A` of the derived
  tensor product of [Stacks, Tag 06YU] on a ringed space.

## Implementation notes

*The three ingredients of the first equality.*  The source's `K ⊗^𝐋 i_*𝒪_z = Li^*K ⊗^𝐋 𝒪_z` is
the projection formula read backwards, and it needs three things, all of them already in the
library:

* **the projection formula at `i`.**  `Ri_*E ⊗^𝐋_{𝒪_W} K ≅ Ri_*(E ⊗^𝐋_{𝒪_Z} Li^*K)` is
  [Stacks, Tag 0B55], and this library's
  `DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_of_isClosedEmbedding`
  proves it for an arbitrary morphism of ringed spaces whose base map is a closed embedding, with
  no hypothesis on either complex.  The general projection formula of [Stacks, Tag 08EU] is *not*
  needed, because `i` is a closed immersion.
* **the direct image of the skyscraper.**  `Ri_*𝒪_z = i_*𝒪_z = 𝒪_{i(z)}`.  The first equality is
  exactness of `i_*` along a closed embedding, in the form
  `DCAG.Thickenings.derivedPushforwardSingleIso`; the second is
  `AlgebraicGeometry.pushforwardResidueFieldSkyscraperIso`.
* **the symmetry of the derived tensor product.**  The projection formula puts `Ri_*E` in the
  *left* tensor slot, whereas `AlgebraicGeometry.derivedTensorResidueFieldSkyscraper` — the form
  [Stacks, Tag 0G03] consumes — puts the skyscraper on the right.  The commutativity constraint
  of [Stacks, Tag 0FPB], re-seated by
  `DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric` so that its tensor product is
  the derived tensor product of [Stacks, Tag 06YU] on the nose, exchanges them.

*Where the hypothesis comes from.*  The source gets `𝒪_z ⊗^𝐋 Li^*K = 0` from disjointness of
supports: `Li^*K = Δ_{Y_s/k,*}𝒪_{Y_s}` is supported on the diagonal and `z` is a closed point off
it.  That implication is
`DCAG.SheafOfModules.DerivedTensorStalk.isZero_derivedTensor_of_disjoint_support` together with
`AlgebraicGeometry.SheafOfModules.cohomologySupportedOn_singleFunctor_skyscraperObj`, which says
the skyscraper at `z` is supported on `closure {z}` — so `{z}` for a closed point.  The support of
`Δ_{Y_s/k,*}𝒪_{Y_s}` itself is
`AlgebraicGeometry.cohomologySupportedOn_singleFunctor_pushforward_unit` ([Stacks, Tag 0CSJ]).

*Why `Ri_*` preserves zero objects is not an instance.*  `Rf_*` is a total right derived functor
and carries no additivity instance.  Along a closed immersion it is isomorphic to the functor
`i_*` induces on derived categories
(`DCAG.ClosedImmersion.derivedPushforwardIsoMapDerivedCategoryOfSchemes`), and that one is
additive because `i_*` is.

*The derived-category model.*  `HasDerivedCategory.standard` is given priority here, as in
`StacksFrontier/AlgebraicGeometry/PseudoCoherent/ClosedImmersionStructureSheaf.lean`, so that the
model agrees with the one the pushforward and projection-formula development is stated over;
`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall` otherwise supplies a competing model at a
smaller universe.

No `stacks` attribute is carried.  Case I is one half of the proof of [Stacks, Tag 0G0R], not a
tagged result of the source, and the covering declarations for [Stacks, Tag 0G03] and
[Stacks, Tag 0B55] are the ones cited above.

## References

* [Stacks Project, Tag 0G0R](https://stacks.math.columbia.edu/tag/0G0R)
* [Stacks Project, Tag 0G03](https://stacks.math.columbia.edu/tag/0G03)
* [Stacks Project, Tag 0B55](https://stacks.math.columbia.edu/tag/0B55)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 0E2K](https://stacks.math.columbia.edu/tag/0E2K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite
open DCAG.SheafOfModules.DerivedMonoidal

universe u

attribute [local instance 100000] HasDerivedCategory.standard
attribute [local instance] DCAG.AssociatedSheaf.hasModuleSheafify
  DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective

namespace AlgebraicGeometry

/-! ### The symmetry of the derived tensor product -/

section Symmetry

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})

/-- **The derived tensor product of [Stacks, Tag 06YU] is symmetric.**  This is the
commutativity constraint of [Stacks, Tag 0FPB], read through
`DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric`, whose monoidal structure has
the derived tensor bifunctor of [Stacks, Tag 06YU] as its tensor product on the nose
(`DCAG.SheafOfModules.DerivedMonoidal.curriedTensor_canonicalDerivedMonoidal`), so no transport
appears in the statement. -/
def derivedTensorSymmIso (A B : DerivedCategory (Modules R)) :
    ((derivedTensorProductFunctor R).obj A).obj B ≅
      ((derivedTensorProductFunctor R).obj B).obj A :=
  letI := canonicalDerivedMonoidal R
  letI := canonicalDerivedSymmetric R
  β_ A B

end Symmetry

end AlgebraicGeometry

end
