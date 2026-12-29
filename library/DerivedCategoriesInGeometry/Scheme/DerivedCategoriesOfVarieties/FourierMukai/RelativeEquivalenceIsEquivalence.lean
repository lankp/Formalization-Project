/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/RelativeEquivalenceIsEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeUnitSingle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernelIdentity
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.BoundedCoherentConditions
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.BoundedCoherent
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import SchemeTheory.ConstructionsOfSchemes.DevissageNoetherian.EmptySupportVanishing
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Comparison
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedScalarRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.LocallyFiniteCohomology
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.StalkExactness
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.InverseSystemsOnASpace
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TensorProduct
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectTriangulated
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedCharacterization
public import Preliminaries.CohomologyOfSheaves.TriangleLemmas
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectProperPushforward
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTensorTorAmplitudeOver
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectFibres
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocalTorDimensionCanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalks
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectObject
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectPerfectObjectsCanonical
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectProperPushforwardBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineSpecBaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.HomComplex.KoszulBraiding
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsModelComp
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineBaseInduction
public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedBaseChangeGlobal
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackNatTransAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompIsoLeftApp
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.KFlatTensor
public import SchemeTheory.CohomologyOfSchemes.BaseChange.TorIndependence.GlobalBaseChange
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorOnModels
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackMap
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackFromTheStalkCriterion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedHom.HomComplexTilde
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedHom.PerfectSource
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import SchemeTheory.Schemes.InternalHomTilde.Basic
public import SchemeTheory.Schemes.Modules.AffineInternalHom
public import SchemeTheory.Schemes.Modules.TildeExactness
public import Preliminaries.Categories.IsoNaturality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparisonNaturality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeCompAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeCompTransport
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentDerivedPullbackOpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StalkCohomologyMap
public import Preliminaries.Categories.Functor.IsIsoMapOfHypothesis
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.PullbackTensorComparison
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import SchemeTheory.LimitsOfSchemes.FinitePresentationDescent
public import SchemeTheory.LimitsOfSchemes.Perfect.Limits
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import SchemeTheory.LimitsOfSchemes.ChowFiniteType.ModuleSupport
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperSupport
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.ModuleIsoFlatness
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Support.Pullback
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackScheme
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentPerfectColimit
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkCompact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkObject
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBaseChange
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BoundedLocalApproximation
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatPushforwardBaseChange
public import SchemeTheory.LimitsOfSchemes.AffineNoetherianApproximation
public import SchemeTheory.LimitsOfSchemes.LimitDescentGlueing.Glueing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedVarieties.FourierMukai.ProjectionFormulaDischarged
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernel
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence

/-!
# The Fourier-Mukai functors of a relative equivalence are equivalences

Let `S` be a scheme, let `f : X ⟶ S` and `g : Y ⟶ S` be smooth and proper, and let `K` be the
Fourier-Mukai kernel of a relative equivalence from `X` to `Y` over `S` in the sense of
[Stacks, Tag 0G0I] (`AlgebraicGeometry.IsRelativeEquivalenceKernel`). Then both Fourier-Mukai
functors attached to `K`,

`Φ_K : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` of [Stacks, Tag 0FYR] and
`Φ_K : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` of [Stacks, Tag 0FYT],

are equivalences. This is [Stacks, Tag 0G0J].

The argument is the source's. The definition of a relative equivalence supplies a perfect `K'`
on `Y ×_S X` whose two convolutions with `K` are the diagonal kernels of
[Stacks, Tag 0FYV]. Composition of Fourier-Mukai functors, [Stacks, Tag 0FYS]
(`AlgebraicGeometry.quasiCoherentFourierMukaiComp`), turns `Φ_{K'} ∘ Φ_K` into the Fourier-Mukai
functor of that convolution; the convolution isomorphism rewrites the kernel as `𝒪_Δ`; and the
clause of [Stacks, Tag 0FYV] identifying `Φ_{𝒪_Δ}` with the identity finishes both composites.
A functor with an inverse up to isomorphism on both sides is an equivalence.

## Main definitions

* `AlgebraicGeometry.DiagonalFourierMukaiIsIdentity` — the clause of [Stacks, Tag 0FYV] that
  `Φ_{𝒪_Δ}` is the identity functor of `D(𝒪_X)`, as a proposition in one variable-free shape.

## Implementation notes

*The two clauses are separate carriers.* The source states one lemma with two conclusions, one
about `D_QCoh` and one about `D_perf`. The two live in different categories and the second needs
an input the first does not, so each is a theorem of its own and each carries the tag.

*Nothing is assumed.* Both theorems take exactly the source's hypotheses — `f` and `g` smooth and
proper, `K` a relative-equivalence kernel — and nothing else. Four auxiliary Stacks results enter
the proof, and each is a theorem of this library, used here directly:

* [Stacks, Tag 08IB] and [Stacks, Tag 08EU], the two inputs that this library's form of
  [Stacks, Tag 0FYS] requires (see the module documentation of
  `Scheme/DerivedCategoriesOfVarieties/FourierMukai/Composition.lean`), are
  `AlgebraicGeometry.derivedBaseChangeIsIsoOnQuasicoherent` and
  `AlgebraicGeometry.projectionFormulaIsIsoOnQuasicoherent`.
* The closing assertion of [Stacks, Tag 0FYV], that `Φ_{𝒪_Δ}` is the identity for a separated
  `f`, is `AlgebraicGeometry.fourierMukaiDiagonalKernelIso`; `f` and `g` are proper, hence
  separated.
* Clause (3) of [Stacks, Tag 0FYT], that `Φ_K` carries perfect objects to perfect objects for a
  perfect `K` and a proper flat `X ⟶ S` of finite presentation, is
  `AlgebraicGeometry.isPerfect_fourierMukai_of_isPerfect_kernel_of_properFlatFinitePresentation`.
  It is what makes the functor `Φ_K : D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` exist, so
  `AlgebraicGeometry.perfectFourierMukai` appeals to it; it is applied to both `K` and `K'`, the
  latter produced inside the definition of a relative equivalence.

The propositions `AlgebraicGeometry.DiagonalFourierMukaiIsIdentity` and
`AlgebraicGeometry.FourierMukaiPreservesPerfect` state the last two of those results in a shape
with no free variables; they are kept because other modules read them, not because anything here
is conditional on them.

Nothing about the class of objects the tag speaks of is narrowed: both theorems are stated for an
arbitrary relative-equivalence kernel over arbitrary smooth proper `f` and `g`.

*Everything else is proved here*: that a perfect kernel has quasi-coherent cohomology, that an
isomorphism of kernels induces an isomorphism of Fourier-Mukai functors, that `X` and `X` are tor
independent over `S` when `f` is flat (needed to apply 0FYS at the triple `(X, Y, X)`), the
descent of the two composite isomorphisms from `D_QCoh` to `D_perf` along the fully faithful
inclusion, and the passage from a two-sided inverse up to isomorphism to an equivalence.

*The perfect case runs through the quasi-coherent one.* [Stacks, Tag 0FYS] is available in this
library only after restricting to `D_QCoh`, as the source states it. Since a perfect complex has
quasi-coherent cohomology, `D_perf(𝒪_X)` sits inside `D_QCoh(𝒪_X)`, and the composite
isomorphisms on `D_perf` are obtained from those on `D_QCoh` by whiskering with that inclusion
and cancelling the fully faithful inclusion of `D_perf` into `D(𝒪_X)`.

## References

* [Stacks Project, Tag 0G0J](https://stacks.math.columbia.edu/tag/0G0J)
* [Stacks Project, Tag 0G0I](https://stacks.math.columbia.edu/tag/0G0I)
* [Stacks Project, Tag 0FYQ](https://stacks.math.columbia.edu/tag/0FYQ)
* [Stacks Project, Tag 0FYR](https://stacks.math.columbia.edu/tag/0FYR)
* [Stacks Project, Tag 0FYS](https://stacks.math.columbia.edu/tag/0FYS)
* [Stacks Project, Tag 0FYT](https://stacks.math.columbia.edu/tag/0FYT)
* [Stacks Project, Tag 0FYV](https://stacks.math.columbia.edu/tag/0FYV)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0B55](https://stacks.math.columbia.edu/tag/0B55)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.PerfectComplexes (IsPerfect)
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

-- The priority selects the standard model of the derived categories, the one the Fourier-Mukai
-- functor, the convolution kernel and the diagonal kernel are all read at, over the locally
-- small model arriving with the imports.
attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Two Stacks results in variable-free shape -/

/-- **The fourth assertion of [Stacks, Tag 0FYV]**: for a separated morphism `f : X ⟶ S`, the
Fourier-Mukai functor of the diagonal kernel `𝒪_Δ = RΔ_{X/S,*}𝒪_X` is the identity functor of
`D(𝒪_X)`.

The source's proof is the chain
`R pr_{2,*}(L pr_1^*M ⊗^𝐋 RΔ_*𝒪_X) = R pr_{2,*}RΔ_*(LΔ^*L pr_1^*M) = M`, whose middle equality
is the general projection formula [Stacks, Tag 0B55]; this library proves the assertion instead
through the computation of `Φ_{Rs_*𝒪_Z}` at a section `s`, as
`AlgebraicGeometry.fourierMukaiDiagonalKernelIso`. This is that statement in a shape with no free
variables, for modules that want it as a single proposition. -/
abbrev DiagonalFourierMukaiIsIdentity : Prop :=
  ∀ {S X : Scheme.{u}} (f : X ⟶ S), IsSeparated f →
    Nonempty (fourierMukai f f (diagonalKernel f) ≅ 𝟭 (DerivedCategory X.Modules))

end AlgebraicGeometry

end
