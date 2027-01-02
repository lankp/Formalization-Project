/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NewShriekPseudoFunctor
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageDualizing
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedTensorProduct
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom

/-!
# Biduality and relative duals

Let $p_1 \colon W \to Y_1$ and $p_2 \colon W \to Y_2$ be morphisms of Noetherian schemes and let
$\omega_i$ be a dualizing complex on $Y_i$ such that $p_1^\times\omega_1$ and $p_2^\times\omega_2$
are isomorphic dualizing complexes on $W$.  If the relative duals of a complex $E$ for $p_1$ and
$p_2$ are isomorphic, then so are $E \otimes^{\mathbf{L}} \mathbf{L}p_1^*\omega_1$ and
$E \otimes^{\mathbf{L}} \mathbf{L}p_2^*\omega_2$.

## Main results

* `AlgebraicGeometry.Scheme.boundedCoherentDerived_of_isDualizingComplex`: a dualizing complex on a
  Noetherian scheme is bounded with coherent cohomology.
* `AlgebraicGeometry.Scheme.Hom.derivedCategoryBMinus_tensor_derivedPullback`: the complex
  $E \otimes^{\mathbf{L}} \mathbf{L}g^*\omega$ is bounded above with coherent cohomology.
* `AlgebraicGeometry.Scheme.Hom.nonempty_tensor_derivedPullback_iso_of_relativeDual_iso`: the
  statement above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 08E8, 0A89, 0AU2.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite DCAG.Duality
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

/-- A dualizing complex on a Noetherian scheme is bounded with coherent cohomology ([Stacks,
Tag 0A89]). -/
theorem boundedCoherentDerived_of_isDualizingComplex {Y : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian Y] {ω : DerivedCategory Y.Modules} (hω : IsDualizingComplex ω) :
    boundedCoherentDerived Y ω := by
  have h : DerivedCategoryB.IsBoundedAbove (((DCAG.SheafOfModules.derivedSheafHom Y.sheaf).obj
      (op Y.structureSheafQc.obj)).obj ω) :=
    isBoundedAbove_derivedSheafHom_of_isDualizingComplex hω Y.plusCoh_structureSheafQc.2
      Y.plusCoh_structureSheafQc.1
  exact ⟨⟨isBoundedBelow_of_isDualizingComplex _ hω, DerivedCategoryB.isBoundedAbove_of_iso
      (RingedSite.derivedStructureSheafHomIso (DCAG.SheafOfModules.ringedSite Y.sheaf) ω) h⟩,
    mem_coherentDerivedCategory_of_isDualizingComplex Y hω⟩

/-- The derived tensor product of complexes which are bounded above with coherent cohomology is
bounded above with coherent cohomology, on a Noetherian scheme ([Stacks, Tag 08E8]). -/
theorem derivedCategoryBMinus_isCoherent_tensor {X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    {E F : DerivedCategory X.Modules} (hE : minusCoh X E) (hF : minusCoh X F) :
    minusCoh X (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj E).obj F) :=
  (isPseudoCoherent_iff_boundedAbove_coherent_homology X
    ⟨_, isQCohAll_derivedTensor
      ((TwistedInverseImageDuality.qcoh_iff_isDQCoh E).1
        (TwistedInverseImageDuality.qcoh_of_isCoherent E hE.2))
      ((TwistedInverseImageDuality.qcoh_iff_isDQCoh F).1
        (TwistedInverseImageDuality.qcoh_of_isCoherent F hF.2))⟩).1
    (RingedSpace.isPseudoCoherent_derivedTensorProduct _
      (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.sheaf) E F
      (isPseudoCoherent_of_minusCoh E hE) (isPseudoCoherent_of_minusCoh F hF))

namespace Hom

variable {W Y₁ Y₂ : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W]
  [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]

/-- For a dualizing complex $\omega$ on $Y$ and a complex $E$ on $X$ which is bounded above with
coherent cohomology, the complex $E \otimes^{\mathbf{L}} \mathbf{L}g^*\omega$ is bounded above with
coherent cohomology. -/
theorem derivedCategoryBMinus_tensor_derivedPullback (p : W ⟶ Y₁) {ω : DerivedCategory Y₁.Modules}
    (hω : IsDualizingComplex ω) {E : DerivedCategory W.Modules} (hE : minusCoh W E) :
    minusCoh W (((derivedTensorProductFunctor W.toRingedSpace.sheaf).obj E).obj
      ((derivedPullback p.toLRSHom.toShHom).obj ω)) :=
  have h := boundedCoherentDerived_of_isDualizingComplex hω
  derivedCategoryBMinus_isCoherent_tensor hE (minusCoh_pull p ω ⟨h.1.2, h.2⟩)

/-- Let $\omega_i$ be a dualizing complex on $Y_i$ such that $p_1^\times\omega_1$ is a dualizing
complex isomorphic to $p_2^\times\omega_2$.  If the relative duals of $E$ for $p_1$ and $p_2$ are
isomorphic, then $E \otimes^{\mathbf{L}} \mathbf{L}p_1^*\omega_1$ and
$E \otimes^{\mathbf{L}} \mathbf{L}p_2^*\omega_2$ are isomorphic, by biduality ([Stacks,
Tag 0A89]). -/
theorem nonempty_tensor_derivedPullback_iso_of_relativeDual_iso (p₁ : W ⟶ Y₁) (p₂ : W ⟶ Y₂)
    {ω₁ : DerivedCategory Y₁.Modules} (h₁ : IsDualizingComplex ω₁)
    {ω₂ : DerivedCategory Y₂.Modules} (h₂ : IsDualizingComplex ω₂)
    (hd : IsDualizingComplex (p₁.twistedDualizingComplex h₁))
    (i : p₁.twistedDualizingComplex h₁ ≅ p₂.twistedDualizingComplex h₂)
    {E : DerivedCategory W.Modules} (hE : minusCoh W E)
    (j : p₁.relativeDual E ≅ p₂.relativeDual E) :
    Nonempty (((derivedTensorProductFunctor W.toRingedSpace.sheaf).obj E).obj
        ((derivedPullback p₁.toLRSHom.toShHom).obj ω₁) ≅
      ((derivedTensorProductFunctor W.toRingedSpace.sheaf).obj E).obj
        ((derivedPullback p₂.toLRSHom.toShHom).obj ω₂)) := by
  let H := RingedSite.derivedSheafHomBifunctor
    (DCAG.SheafOfModules.ringedSite W.sheaf)
  have hd' := isDualizingComplex_of_iso i hd
  have b₁ := isIso_derivedBiduality_of_isDualizingComplex _ _ hd
    (p₁.derivedCategoryBMinus_tensor_derivedPullback h₁ hE).2
  have b₂ := isIso_derivedBiduality_of_isDualizingComplex _ _ hd'
    (p₂.derivedCategoryBMinus_tensor_derivedPullback h₂ hE).2
  let e := p₁.dualTensorPullbackIso h₁ E ≪≫ j ≪≫ (p₂.dualTensorPullbackIso h₂ E).symm
  exact ⟨@asIso _ _ _ _ _ b₁ ≪≫ (H.mapIso e.symm.op).app _ ≪≫ (H.obj _).mapIso i ≪≫
    (@asIso _ _ _ _ _ b₂).symm⟩

end Hom

end AlgebraicGeometry.Scheme
