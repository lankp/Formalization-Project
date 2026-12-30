/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/AnyModelRightAdjoint/QcqsRightAdjointAnyModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Preliminaries.MoreOnAlgebra.Perfect.RegularAnyModel
public import Preliminaries.Tags.StacksAttribute

/-!
# The right adjoint of `Rf_*` on `D_QCoh`, at an arbitrary chosen derived category

[Stacks, Tag 0A9E] says that for a morphism `f : X ⟶ Y` between quasi-compact and quasi-separated
schemes the functor `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` has a right adjoint — the twisted inverse
image `f^×`. The source's proof is Brown representability ([Stacks, Tag 0A8G]) and is carried out
in
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/QcqsCompactGeneration.lean`,
as
`DCAG.Duality.DerivedPushforward.isLeftAdjoint_qcqsRestrictedDerivedPushforward_of_qcqs`.

That proof can only be run at a **locally small** model of the derived categories.
`HasDerivedCategory.{w} C`
carries the localized category as *data*, and Brown representability asks for direct sums indexed
by the morphism universe of the category; at `CategoryTheory.HasDerivedCategory.standard` that
universe is `u + 1` while direct sums of `𝒪_X`-modules are indexed by `Type u`, so the hypothesis
is false there rather than merely unavailable. The Brown proof is therefore pinned to
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`, whose morphisms live in `Type u`.

A statement proved at one model says nothing about another until it is transported, and the
consumers of the adjoint in this development — the sheafy trace map of [Stacks, Tag 0B6H] and
[Stacks, Tag 0B6I] in `StacksFrontier/AlgebraicGeometry/Duality/SheafyTrace.lean` and
`library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/SheafyTraceGlobalHom.lean` — run at
`HasDerivedCategory.standard` and take the adjoint as a hypothesis for exactly this reason. This
file removes the pin: the conclusion of [Stacks, Tag 0A9E] holds at **every** chosen model, in
particular at the standard one.

## The transport

Two chosen models of `D(𝒪_Z)` are compared by `DCAG.Perfect.derivedEquivalence`, the
equivalence coming from the uniqueness of the localization of the homotopy category, and that
equivalence identifies the cohomology functors of the two models
(`DCAG.DerivedModel.modelEquivCompHomologyFunctorIso`). So it carries the objects with
quasi-coherent cohomology to the objects with quasi-coherent cohomology, in both directions, and
restricts to an equivalence `D_QCoh(𝒪_Z)` at the one model `≌` `D_QCoh(𝒪_Z)` at the other. It
also intertwines the two readings of `Rf_*`, both being total right derived functors of degreewise
direct image followed by a localization
(`DCAG.DerivedModel.rightDerivedModelIso`). The square of those four functors commutes, so
a left adjoint at one model is, up to the two equivalences, a left adjoint at the other.

## Main definitions

* `DCAG.Duality.AnyModel.quasiCoherentModelEquiv` — `D_QCoh(𝒪_Z)` read at two chosen models of
  `D(𝒪_Z)`: the restriction of the comparison equivalence.

## Implementation notes

**Nothing is assumed.** The only input about the geometry of `f` is
[Stacks, Tag 0A9E] at the locally small model and part (1) of [Stacks, Tag 08D5] at an arbitrary
model, `AlgebraicGeometry.AnyModel.isQuasicoherent_homologyFunctor_derivedPushforward_of_qcqs`;
both are unconditional. The hypotheses of the statements below are `CompactSpace` and
`QuasiSeparatedSpace` on the two schemes, which is the tag's hypothesis that `X` and `Y` be
quasi-compact and quasi-separated; the quasi-compactness and quasi-separatedness of the *morphism*
that the proof uses are derived from them by instance search
(`AlgebraicGeometry.quasiCompact_of_compactSpace`,
`AlgebraicGeometry.QuasiSeparated.of_quasiSeparatedSpace`), which is the source's own step through
[Stacks, Tag 01KV] and [Stacks, Tag 03GI].

**The two models are not required to have the same morphism universe.** `D_QCoh(𝒪_X)` and
`D_QCoh(𝒪_Y)` at one model are compared with the same two at another, and the two models may be
any pair; what is required is that the chosen models of `D(𝒪_X)` and `D(𝒪_Y)` have the *same*
morphism universe as each other, which is what writing down `Rf_*` needs.

**All `HasDerivedCategory` arguments are explicit.** The import closure carries the locally small
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory` as a global instance, so a left implicit
argument would silently elaborate at that model and the statements would say nothing new.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A8G](https://stacks.math.columbia.edu/tag/0A8G)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 01KV](https://stacks.math.columbia.edu/tag/01KV)
* [Stacks Project, Tag 03GI](https://stacks.math.columbia.edu/tag/03GI)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open DCAG.DerivedModel

universe w z u

namespace DCAG.Duality.AnyModel

/-! ### `D_QCoh(𝒪_Z)` at two chosen models -/

/-- Quasi-coherence of a sheaf of modules on a scheme is closed under isomorphism: it is the first
of the three conditions in
`DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre`, spelled at
`AlgebraicGeometry.Scheme.Modules`, which is the spelling the quasi-coherent derived category is
cut out in. -/
theorem isClosedUnderIsomorphisms_isQuasicoherent (Z : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent Z.ringCatSheaf :
      ObjectProperty Z.Modules).IsClosedUnderIsomorphisms :=
  (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre
    Z).isClosedUnderIsomorphisms

/-- The property of an object of a chosen model of `D(𝒪_Z)` that all of its cohomology sheaves are
quasi-coherent: the property whose full subcategory is `D_QCoh(𝒪_Z)`. -/
abbrev quasiCoherentProp (Z : Scheme.{u}) (h : HasDerivedCategory.{w} Z.Modules) :
    ObjectProperty (@DerivedCategory Z.Modules _ _ h) :=
  @DerivedCategoryB.derivedCategoryB Z.Modules _ _ h
    (SheafOfModules.isQuasicoherent Z.ringCatSheaf)

/-- Having quasi-coherent cohomology in every degree is closed under isomorphism: the cohomology
functors carry an isomorphism to an isomorphism, and quasi-coherence of a sheaf of modules is
closed under isomorphism. -/
theorem isClosedUnderIsomorphisms_quasiCoherentProp (Z : Scheme.{u})
    (h : HasDerivedCategory.{w} Z.Modules) :
    (quasiCoherentProp Z h).IsClosedUnderIsomorphisms where
  of_iso e hK n :=
    (isClosedUnderIsomorphisms_isQuasicoherent Z).of_iso
      ((@DerivedCategory.homologyFunctor Z.Modules _ _ h n).mapIso e) (hK n)

/-- **Quasi-coherence of all cohomology sheaves is model-independent.** The comparison equivalence
of two chosen models of `D(𝒪_Z)` identifies their cohomology functors, so an object of the first
model has quasi-coherent cohomology exactly when its image in the second does. -/
theorem inverseImage_quasiCoherentProp (Z : Scheme.{u})
    (h₁ : HasDerivedCategory.{w} Z.Modules) (h₂ : HasDerivedCategory.{z} Z.Modules) :
    (quasiCoherentProp Z h₂).inverseImage (Perfect.derivedEquivalence h₁ h₂).functor =
      quasiCoherentProp Z h₁ := by
  funext K
  exact propext (forall_congr' fun n =>
    @prop_iff_of_iso _ _ _ (isClosedUnderIsomorphisms_isQuasicoherent Z) _ _
    ((modelEquivCompHomologyFunctorIso h₁ h₂ n).app K))

/-- **`D_QCoh(𝒪_Z)` read at two chosen models of `D(𝒪_Z)`.** The comparison equivalence of the two
models restricts to the full subcategories of objects with quasi-coherent cohomology, that
property being model-independent. -/
def quasiCoherentModelEquiv (Z : Scheme.{u}) (h₁ : HasDerivedCategory.{w} Z.Modules)
    (h₂ : HasDerivedCategory.{z} Z.Modules) :
    @quasiCoherentDerivedCategory Z h₁ ≌ @quasiCoherentDerivedCategory Z h₂ :=
  letI := isClosedUnderIsomorphisms_quasiCoherentProp Z h₂
  Equivalence.congrFullSubcategory (Perfect.derivedEquivalence h₁ h₂)
      (inverseImage_quasiCoherentProp Z h₁ h₂)

end DCAG.Duality.AnyModel

end
