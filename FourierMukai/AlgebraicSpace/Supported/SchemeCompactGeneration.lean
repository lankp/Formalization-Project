/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.StacksBridges
import FourierMukai.ForStacks.CategoryTheory.Triangulated.CompactGenerationAdjunction
import FourierMukai.Tags.Attribute
import FourierMukai.WeakApproximability.Defs
import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.QcqsPerfectGenerator
import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.SupportedCompactPerfect
import StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.DirectSums
import StacksFrontier.AlgebraicGeometry.Perfect.QuasiCoherentDerived.QcqsCompactIsPerfect
import StacksFrontier.AlgebraicGeometry.Perfect.SupportedClassicalGenerator

/-!
# Compact generation of `D_{qc,Z}(X)` for a scheme

[GL26, Example 2.2] as printed, for a quasi-compact quasi-separated scheme `X` and a closed
`Z ⊆ X` with quasi-compact complement: `D_{QCoh,Z}(𝒪_X)` has direct sums and a compact perfect
generator whose thick envelope is the subcategory of compact objects, and its compact objects are
the perfect ones.  With `Z = X` this is `D_qc(X)^c = Perf(X)`, with a classical generator.

Everything is AxiomMath's, used by name: [Stacks, Tag 0A9A] (the perfect generator), [Stacks,
Tag 0A9B] (compact = perfect, supported), [Stacks, Remark 0GEG] (the generator classically
generates the perfect objects, supported), [Stacks, Tag 09M1] (compact = perfect), [Stacks,
Remark 0GEF] (classical generation).

## Main results

* `RelativeFM.Spaces.Supported.quasiCoherentSupported_compactlyGenerated`: **[GL26, Example 2.2]**
  for schemes, at an arbitrary model of the derived category.
* `RelativeFM.Spaces.Supported.quasiCoherent_compactlyGenerated`: the case `Z = X`, for
  `D_QCoh(𝒪_X)` at the locally small model.
* `RelativeFM.Spaces.Supported.quasiCoherentSupported_compactlyGenerated_nonVacuity`: the
  hypotheses hold for `Spec ℤ`.

## Implementation notes

AxiomMath proves [Stacks, Tag 0A9B] at the locally small model
`SheafOfModules.hasDerivedCategory`, where the morphisms of `D(𝒪_X)` lie in the universe of the
`𝒪_X`-modules; the comparison `supportedModelEquiv` of two models of `D_{QCoh,Z}(𝒪_X)` carries
compactness and perfectness to an arbitrary model.  Perfectness at an arbitrary model is
AxiomMath's `perfectSupported`, whose model is its instance argument.  The case `Z = X` is stated
for `D_QCoh(𝒪_X)` at the locally small model, the model of [Stacks, Tags 09M1, 0GEF] in AxiomMath.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
* [Stacks Project, Tag 0A9B](https://stacks.math.columbia.edu/tag/0A9B)
* [Stacks Project, Tag 0GEG](https://stacks.math.columbia.edu/tag/0GEG)
* [Stacks Project, Tag 09M1](https://stacks.math.columbia.edu/tag/09M1)
* [Stacks Project, Tag 0GEF](https://stacks.math.columbia.edu/tag/0GEF)
-/

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry RelativeWeakApprox
open Stacks.Duality Stacks.Duality.SupportedClassicalGenerator

namespace RelativeFM.Spaces.Supported

universe w u

section AnyModel

variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
  [h : HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  (Z : Set X) (hZ : IsClosed Z) (hZc : _root_.IsCompact Zᶜ)

include hZ hZc in
/-- **[Stacks, Tag 0A9B]** at an arbitrary model: for `X` quasi-compact and quasi-separated and
`Z` closed with quasi-compact complement, an object of `D_{QCoh,Z}(𝒪_X)` is compact if and only
if it is perfect.  AxiomMath's `Stacks.Duality.Supported.isCompactObject_iff_isPerfect_of_isClosed`
at the locally small model, carried along `supportedModelEquiv`. -/
theorem isCompactObject_iff_perfectSupported (E : QuasiCoherentSupportedDerivedCategory X Z) :
    IsCompactObject.{u} E ↔ perfectSupported X Z E := by
  let s := SheafOfModules.hasDerivedCategory X.ringCatSheaf
  let e := supportedModelEquiv X Z h s
  let := StacksDraft.DerivedModel.shiftFunctor_additive h
  let := StacksDraft.DerivedModel.shiftFunctor_additive s
  have := supportedModelEquiv_functor_isTriangulated X Z h s
  rw [← e.isCompactObject_functor_obj_iff, perfectSupported,
    ← isPerfect_supportedModelEquiv_functor_obj_iff X Z h s E]
  exact Supported.isCompactObject_iff_isPerfect_of_isClosed X Z hZ hZc _

include hZ hZc in
/-- **Example 2.2** ([GL26], no label), for schemes.  Let `X` be a quasi-compact
quasi-separated scheme and `Z ⊆ X` closed with quasi-compact complement.  Then
`D_{qc,Z}(X) = D_{QCoh,Z}(𝒪_X)` has small direct sums, a single compact generator `P` which is
perfect and whose thick envelope is the subcategory of compact objects, and its compact objects
are exactly the perfect ones.  In particular `Perf(X) ∩ D_{qc,Z}(X)` has a classical generator;
the case `Z = X` is `quasiCoherent_compactlyGenerated`.  Stated at an arbitrary model of the
derived category.

Source statement: "Let $X$ be a quasi-compact quasi-separated scheme.  Then
$D_{\operatorname{qc}}(X)^c=\operatorname{Perf}(X)$, and moreover, $\operatorname{Perf}(X)$
admits a classical generator.  See [BvdB03, Theorem 3.1.1].  More generally, let $Z\subseteq X$
be closed with quasi-compact complement.  By [Rou08, Theorem 6.8],
$D_{\operatorname{qc},Z}(X)$ is compactly generated by a single object.  Hence,
$\operatorname{Perf}(X)\cap D_{\operatorname{qc},Z}(X)$ admits a classical generator."

This is the scheme form of the statement; the form for algebraic spaces is
`RelativeFM.SpacesVerified.dqcZ_compactlyGenerated_unconditional`, and the equivalence
`quasiCoherentSupportedEquivalence` relates the two for a scheme regarded as an algebraic space.
The proof is AxiomMath's, by name: [Stacks, Tag 0A9A] and [Stacks, Remark 0GEG]
(`exists_perfectSupported_isWeakTriangulatedGenerator`,
`triangEnvelope_eq_perfectSupported_of_isWeakTriangulatedGenerator`), [Stacks, Tag 0A9B]
(`isCompactObject_iff_perfectSupported`), and the direct sums
(`Supported.hasCoproducts_quasiCoherentSupportedDerivedCategory`).

Perfectness is AxiomMath's `perfectSupported`, the perfectness of [Stacks, Remark 0GEG] at the
model in force; at the locally small model it agrees with `RingedSpace.IsPerfect`, the
perfectness of [Stacks, Tag 0A9B] (AxiomMath's
`AlgebraicGeometry.RingedSpace.isPerfect_iff_perfectComplexes_isPerfect`). -/
@[paper GL26 "2.2"]
theorem quasiCoherentSupported_compactlyGenerated :
    HasCoproducts.{u} (QuasiCoherentSupportedDerivedCategory X Z) ∧
      (∃ P : QuasiCoherentSupportedDerivedCategory X Z,
        perfectSupported X Z P ∧ IsCompactObject.{u} P ∧ IsPaperGenerator P ∧
          (ObjectProperty.singleton P).triangEnvelope =
            IsCompactObject.{u} (C := QuasiCoherentSupportedDerivedCategory X Z)) ∧
      ∀ E : QuasiCoherentSupportedDerivedCategory X Z,
        IsCompactObject.{u} E ↔ perfectSupported X Z E := by
  have hc := isCompactObject_iff_perfectSupported X Z hZ hZc
  obtain ⟨G, hGp, hGg⟩ := exists_perfectSupported_isWeakTriangulatedGenerator X Z hZ hZc
  refine ⟨Supported.hasCoproducts_quasiCoherentSupportedDerivedCategory X Z,
    ⟨G, hGp, (hc G).2 hGp, (Stacks.isWeakTriangulatedGenerator_singleton_iff G).1 hGg, ?_⟩, hc⟩
  rw [triangEnvelope_eq_perfectSupported_of_isWeakTriangulatedGenerator X Z G hGp hGg]
  ext E
  exact (hc E).symm

end AnyModel

section LocallySmall

attribute [local instance] SheafOfModules.hasDerivedCategory
  AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]

/-- **[GL26, Example 2.2]** for `Z = X`: for a quasi-compact quasi-separated scheme `X`,
`D_qc(X) = D_QCoh(𝒪_X)` has small direct sums, a single compact generator which is perfect and
whose thick envelope is the subcategory of compact objects, and its compact objects are exactly
the perfect ones: `D_qc(X)^c = Perf(X)`, and `Perf(X)` has a classical generator.  Stated at the
locally small model of the derived category (`SheafOfModules.hasDerivedCategory`,
`Scheme.Modules.hasDerivedCategory`), the model at which AxiomMath states [Stacks, Tags 09M1,
0GEF] for `D_QCoh(𝒪_X)`.  AxiomMath's [Stacks, Tag 09M1]
(`QcqsPerfect.isCompactObject_iff_isPerfect`), [Stacks, Remark 0GEF]
(`PerfectClassicalGenerator.triangEnvelope_eq_perfectObjects_of_isWeakTriangulatedGenerator`)
and the perfect generator of [Stacks, Tag 0A9A] for `T = X`
(`SupportedGeneration.exists_isPerfect_quasiCoherentSupported_isWeakGenerator_of_qcqs`), all
in the namespace `Stacks.Duality`. -/
theorem quasiCoherent_compactlyGenerated :
    HasCoproducts.{u} (quasiCoherentDerivedCategory X) ∧
      (∃ P : quasiCoherentDerivedCategory X,
        RingedSpace.IsPerfect (X := X.toRingedSpace) P.obj ∧
          IsCompactObject.{u} P ∧ IsPaperGenerator P ∧
          (ObjectProperty.singleton P).triangEnvelope =
            IsCompactObject.{u} (C := quasiCoherentDerivedCategory X)) ∧
      ∀ E : quasiCoherentDerivedCategory X, IsCompactObject.{u} E ↔
        RingedSpace.IsPerfect (X := X.toRingedSpace) E.obj := by
  have hc := QcqsPerfect.isCompactObject_iff_isPerfect X
  obtain ⟨P, hP, hPq, hPg⟩ :=
    SupportedGeneration.exists_isPerfect_quasiCoherentSupported_isWeakGenerator_of_qcqs
      X Set.univ isClosed_univ (by simp)
  let G : quasiCoherentDerivedCategory X := ⟨P, hPq.1⟩
  have hG : (ObjectProperty.singleton G).IsWeakTriangulatedGenerator := by
    rw [ObjectProperty.isWeakTriangulatedGenerator_iff]
    intro K hK
    by_contra hne
    push Not at hne
    have hGK : ∀ (n : ℤ) (g : G⟦n⟧ ⟶ K), g = 0 := fun n g ↦ by
      have hf := hne G (by simp) (-n)
        ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).inv.app G ≫ g⟦-n⟧')
      rw [Preadditive.IsIso.comp_left_eq_zero] at hf
      exact (shiftFunctor _ (-n)).map_injective (by rw [hf, Functor.map_zero])
    exact hK (ObjectProperty.isZero_fullSubcategory_of_isZero_obj
      (hPg K.obj ⟨K.2, fun _ _ hx ↦ absurd trivial hx⟩
        ((QcqsGeneration.forall_hom_shift_eq_zero_iff _ G K).1 hGK)))
  refine ⟨DerivedPushforward.hasCoproducts_quasiCoherentDerivedCategory X,
    ⟨G, hP, (hc G).2 hP, (Stacks.isWeakTriangulatedGenerator_singleton_iff G).1 hG, ?_⟩, hc⟩
  rw [PerfectClassicalGenerator.triangEnvelope_eq_perfectObjects_of_isWeakTriangulatedGenerator
    X G hP hG]
  ext E
  exact (hc E).symm

/-- **Non-vacuity of [GL26, Example 2.2] for schemes**: for `X = Spec ℤ` and `Z = X` every
hypothesis holds (`Spec ℤ` is quasi-compact and quasi-separated, `X` is closed with empty
complement), and `D_{QCoh,X}(𝒪_X)` has small direct sums and a compact perfect object. -/
theorem quasiCoherentSupported_compactlyGenerated_nonVacuity :
    HasCoproducts.{0} (QuasiCoherentSupportedDerivedCategory (Spec (CommRingCat.of ℤ)) Set.univ) ∧
      ∃ P : QuasiCoherentSupportedDerivedCategory (Spec (CommRingCat.of ℤ)) Set.univ,
        perfectSupported _ _ P ∧ IsCompactObject.{0} P :=
  let ⟨hco, ⟨P, hP, hPc, _⟩, _⟩ :=
    quasiCoherentSupported_compactlyGenerated _ Set.univ isClosed_univ (by simp)
  ⟨hco, P, hP, hPc⟩

end LocallySmall

end RelativeFM.Spaces.Supported
