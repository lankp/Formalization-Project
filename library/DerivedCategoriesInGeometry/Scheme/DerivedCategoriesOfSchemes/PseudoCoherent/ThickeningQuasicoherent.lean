/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/ThickeningQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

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
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Nakayama
public import Preliminaries.Tags.StacksAttribute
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

/-!
# Quasi-coherent cohomology along an affine finite-order thickening

Let `f : R ⟶ S` be a surjection of commutative rings whose kernel is nilpotent, so that
`i = Spec f : Spec S ⟶ Spec R` is a finite-order thickening, and let `A` be an object of
`D(𝒪_{Spec R})` whose derived pullback `Li^*A` is pseudo-coherent. This file proves that the
cohomology sheaves of `A` are all quasi-coherent, that is, that `A` lies in
`D_QCoh(𝒪_{Spec R})`.

That is the first paragraph of the source's proof of [Stacks, Tag 0DJX], and it is the one
hypothesis that
`DCAG.Thickenings.isPseudoCoherent_of_derivedPullback_specMap_of_isQuasicoherent` of
`StacksFrontier.AlgebraicGeometry.PseudoCoherent.ThickeningAffine` carries beyond the rest of the
development; with this file that hypothesis can be discharged, and the affine case of
[Stacks, Tag 0DJX] — hence, through
`StacksFrontier.AlgebraicGeometry.PseudoCoherent.Thickening`, the tag itself — is unconditional.

## Supporting definitions

* `DCAG.Thickenings.specDerivedTensor` — `⊗ᴸ_{𝒪_{Spec R}}` at the standard model.
* `DCAG.Thickenings.derivedPushforwardQIsoOfIsClosedEmbedding` — `i_* = Ri_*` for a closed
  embedding: `Ri_*(QC) ≅ Q(i_*C)` for every complex `C`.
* `DCAG.Thickenings.derivedPushforwardSingleIso` — the same on a module placed in degree zero.
* `DCAG.Thickenings.specDerivedTensorUnitIso` — `𝒪_{Spec R}[0] ⊗ᴸ A ≅ A`.

## The three steps

**[Stacks, Tag 08DX] at the standard model.**
`DCAG.Duality.isQuasicoherent_homology_derivedTensor` is the tag for an arbitrary scheme, but
at the *locally small* model of the derived category. Its
file records that as forced by the essential surjectivity of derived sheafification,
[Stacks, Tag 06Z0], being available only there. That is no longer so — it is
`AlgebraicGeometry.StandardModel.exists_iso_mapDerivedCategory` — and since that is the only
locally small-pinned input of the affine case, the affine case runs verbatim at the standard
model. It is reproved here rather than transported, because transport would need an equivalence
of the two models identified with derived sheafification; every other input
(`AlgebraicGeometry.affineTensorComplexIso`, `AlgebraicGeometry.kFlat_tilde`,
`CochainComplex.KFlat.chosenResolution`) mentions no derived category or carries a free model
binder.

**The projection formula for a closed embedding.** For `i : X ⟶ Y` a morphism of ringed spaces
whose underlying map is a homeomorphism onto a closed subset, and arbitrary `F ∈ D(𝒪_X)` and
`E ∈ D(𝒪_Y)`, there is an object `D` of `D(𝒪_X)` with `D ≅ F ⊗ᴸ_{𝒪_X} Li^*E` and
`(Ri_*F) ⊗ᴸ_{𝒪_Y} E ≅ Ri_*D`. **What is not proved is that the second isomorphism is the
projection-formula morphism of [Stacks, Tag 0B53]**, and that is why no declaration here carries
the tag 0B55 for its conclusion: the mate computation identifying the two is still absent, and
is described in the module notes of
`DCAG.Cohomology.ClosedEmbeddingProjectionFormulaComplexes.complexProjectionFormulaIso`. The
dévissage does not need it — only membership in a subcategory closed under isomorphism is
transported — so `D` is produced directly from a K-flat presentation: `E` is replaced by a K-flat
complex `B^•` and `F` by the class of an arbitrary complex `A^•`, and then the chain-level
isomorphism `Tot(i_*A^• ⊗ B^•) ≅ i_*Tot(A^• ⊗ i^*B^•)` of
`complexProjectionFormulaIso` is read on both sides through the one-sided K-flat comparison
`comparisonRight` of the two derived tensor products, through
`DCAG.DerivedPullback.isIso_derivedPullbackComplexComparison_app_of_kFlat` (so that `i^*B^•`
computes `Li^*E`, the pullback being K-flat by [Stacks, Tag 06YC]) and through
`derivedPushforwardQIsoOfIsClosedEmbedding` (so that `i_*` computes `Ri_*`). Only the *right*
one-sided comparison is used, so no flatness is imposed on `A^•`.

**The dévissage.** `DCAG.Thickenings.prop_of_isNilpotent_of_smul_eq_bot` reduces the property
`P N`, that `Ñ[0] ⊗ᴸ_{𝒪_{Spec R}} A` has quasi-coherent cohomology, from `N = R` — where the unit
`specDerivedTensorUnitIso` turns `P R` into the conclusion — to modules annihilated by
`I = ker f`, through extensions. Stability under extensions is the five-term weak Serre property
of the quasi-coherent modules ([Stacks, Tag 01LA]) applied to the distinguished triangle obtained
by tensoring with `A` the triangle of a short exact sequence of associated sheaves; `M ↦ M̃` is
exact by `AlgebraicGeometry.tilde.preservesFiniteLimits`, and `- ⊗ᴸ A` is exact by the
`exact_left` field of the derived tensor product. A module annihilated by `I` is restricted from
an `S`-module `M` by `DCAG.Thickenings.exists_restrictScalars_iso_of_smul_eq_bot`, so that
`Ñ ≅ i_*(M̃)` by `DCAG.Descent.restrictScalarsCompTildeIso`; the projection formula above then
writes `Ñ[0] ⊗ᴸ A` as `Ri_*D` with `D ≅ M̃[0] ⊗ᴸ_{𝒪_{Spec S}} Li^*A`, whose two factors are in
`D_QCoh(𝒪_{Spec S})` — the first because `M̃` is quasi-coherent, the second by
[Stacks, Tag 08E5] applied to the pseudo-coherence hypothesis. So `D` is in `D_QCoh` by the first
step and `Ri_*D` by [Stacks, Tag 08D5].

## Implementation notes

Everything is at `CategoryTheory.HasDerivedCategory.standard`, the model of the pseudo-coherence
development, and the local instance carries a high priority because the import closure also
supplies the global locally small instances of
`library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean`, which a default-priority
local
attribute would not beat. No transport between models occurs: `complexProjectionFormulaIso` and
the chain-level K-flatness statements mention no derived category,
`DCAG.DerivedPullback.isIso_derivedPullbackComplexComparison_app_of_kFlat` and
`DCAG.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived` carry free model binders, and
[Stacks, Tag 08D5] and the unit of the derived tensor product are themselves stated at the
standard model.

*The spellings of the category of modules.* `(Spec R).Modules`,
`StrictlyPerfect.OXMod (Spec R).toRingedSpace`,
`SheafOfModules (structureSheafRing (Spec R).toRingedSpace)` and
`DCAG.DerivedTensor.RingedSite.Modules (Spec R).sheaf` are one type with one set of instances
up to `rfl`, but `AlgebraicGeometry.Scheme.Modules` is not reducible, so instance search does not
cross between them. Every crossing below is therefore made by a type ascription in term position
— in particular the two `let`s giving `(- ⊗ᴸ A)` its `CommShift` and `IsTriangulated` instances
at the `specDerivedTensor` spelling, where searching for them at the ringed-site spelling
instead fails on the additivity of the shift functors.

*Why the unit isomorphism needs its instances reseated.* The unit of the derived tensor product
is stated over a `AlgebraicGeometry.RingedSite`, and `DCAG.Thickenings.specRingedSite` unfolds
to `DCAG.Cohomology.SpaceInverseSystems.ringedSiteOfSpace`, a plain `def`; so instance search
does not see that its sheaf of rings is the structure sheaf of `Spec R`, and the three instance
arguments of the ringed-site statement are supplied explicitly in
`specDerivedTensorUnitIso`. This is the same device, for the same reason, as the explicit
binders of `DCAG.Cohomology.PerfectPushforward.tensorStructureComplexIso`.

## References

* [Stacks Project, Tag 0DJX](https://stacks.math.columbia.edu/tag/0DJX)
* [Stacks Project, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08E5](https://stacks.math.columbia.edu/tag/08E5)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 0B55](https://stacks.math.columbia.edu/tag/0B55)
* [Stacks Project, Tag 06YC](https://stacks.math.columbia.edu/tag/06YC)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open StrictlyPerfect
open CochainComplex.DerivedExtensionScalars
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.Thickenings

/-! ### The derived pushforward along a closed embedding, computed termwise -/

section ClosedEmbedding

open RingedSpaceModuleAdjunction

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (g : X ⟶ Y)

/-- **`Rg_*` is computed by applying `g_*` termwise**, for a morphism of ringed spaces whose
underlying continuous map is a homeomorphism onto a closed subset: for every complex `C` of
`𝒪_X`-modules, `Rg_*(QC) ≅ Q(g_*C)`.

Pushforward along such a `g` is exact ([Stacks, Tag 08KS],
`DCAG.ClosedImmersion.preservesFiniteColimits_modulePushforward`), so the functor it induces on
derived categories is already a total right derived functor; the isomorphism of the two models is
`DCAG.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived`, and
`CategoryTheory.Functor.mapDerivedCategoryFactors` evaluates the induced functor on the class of
a complex. -/
public def derivedPushforwardQIsoOfIsClosedEmbedding
    (hg : Topology.IsClosedEmbedding (ConcreteCategory.hom g.hom.base))
    (C : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) :
    (derivedPushforward g).obj (DerivedCategory.Q.obj C) ≅
      DerivedCategory.Q.obj (((modulePushforward g).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj C) :=
  letI := DCAG.ClosedImmersion.preservesFiniteColimits_modulePushforward g hg
  ((DCAG.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived
      (modulePushforward g)).app (DerivedCategory.Q.obj C)).symm ≪≫
    (modulePushforward g).mapDerivedCategoryFactors.app C

end ClosedEmbedding

/-! ### Two auxiliary identifications -/

section ClosedEmbeddingSingle

open RingedSpaceModuleAdjunction

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (g : X ⟶ Y)

/-- **`Rg_*` of a module placed in degree zero is its pushforward placed in degree zero**, for a
morphism of ringed spaces whose underlying continuous map is a homeomorphism onto a closed
subset. This is `derivedPushforwardQIsoOfIsClosedEmbedding` read through
`CategoryTheory.HomologicalComplex.singleMapHomologicalComplex`, which says that applying `g_*`
termwise to a complex concentrated in degree zero gives a complex concentrated in degree
zero. -/
public def derivedPushforwardSingleIso
    (hg : Topology.IsClosedEmbedding (ConcreteCategory.hom g.hom.base))
    (M : SheafOfModules.{u} (structureSheafRing X)) :
    (derivedPushforward g).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).obj M) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) 0).obj
        ((modulePushforward g).obj M) :=
  (derivedPushforward g).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ
        (SheafOfModules.{u} (structureSheafRing X)) 0).app M) ≪≫
    derivedPushforwardQIsoOfIsClosedEmbedding g hg _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (modulePushforward g) (ComplexShape.up ℤ) 0).app M) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ (SheafOfModules.{u} (structureSheafRing Y)) 0).app
      ((modulePushforward g).obj M)).symm

end ClosedEmbeddingSingle

end DCAG.Thickenings

end
