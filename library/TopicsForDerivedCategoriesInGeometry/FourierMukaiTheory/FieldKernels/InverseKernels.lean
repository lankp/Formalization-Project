/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.CompositionIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ConvolutionAssociativity
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernelUnit
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.KernelCategory
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Varieties.Cohomology.KunnethLowDegree.DirectImage
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.AdjointKernels
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.IdentityKernel
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeConvolution

/-!
# The inverse kernel of a Fourier–Mukai equivalence

Let $Y_1$ and $Y_2$ be proper schemes over a field $k$ which are Fourier–Mukai partners given by
$E$, and let $s \colon Y_2 \times_k Y_1 \to Y_1 \times_k Y_2$ exchange the factors.

## Main results

* `DCAG.FieldKernels.IsPartnerKernel.nonempty_convolution_rightKernel_iso_diagonal` and
  `DCAG.FieldKernels.IsPartnerKernel.nonempty_rightKernel_convolution_iso_diagonal`: the
  convolutions of $E$ and $\mathbf{L}s^*E^r$ in both orders are the structure sheaves of the
  diagonals.
* `DCAG.FieldKernels.IsPartnerKernel.nonempty_iso_of_iso_on_boundedCoherentDerived`: the
  kernel $E$ is determined by the restriction of $\Phi_E$ to the bounded complexes with coherent
  cohomology.
* `DCAG.FieldKernels.IsPartnerKernel.nonempty_leftKernel_iso_rightKernel`: $E^\ell$ and
  $E^r$ are isomorphic.

## References

* [Stacks Project, Tag 0FYS](https://stacks.math.columbia.edu/tag/0FYS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback)
open AlgebraicGeometry CategoryTheory Limits
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform
open DCAG.Duality hiding derivedPullback
open DCAG.KunnethLowDegree (flat_of_spec_field)
open DCAG.CompleteIntersection (derivedPushforwardStructureSheaf)
open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

section Convolution

variable {k : Type u} [Field k] {Y₁ Y₂ Y₃ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k)) (f₃ : Y₃ ⟶ Spec (.of k)) [IsProper f₁] [IsProper f₂] [IsProper f₃]

/-- The integral transform whose kernel is the convolution of $K$ and $K'$ is the composition of
the integral transforms with kernels $K$ and $K'$, on the complexes with quasi-coherent
cohomology. -/
def fourierMukaiConvolutionCompIso {K : DerivedCategory (pullback f₁ f₂).Modules}
    (hK : derivedQuasiCoherent (pullback f₁ f₂) K)
    {K' : DerivedCategory (pullback f₂ f₃).Modules}
    (hK' : derivedQuasiCoherent (pullback f₂ f₃) K') :
    (derivedQuasiCoherent Y₁).ι ⋙ fourierMukai f₁ f₂ K ⋙ fourierMukai f₂ f₃ K' ≅
      (derivedQuasiCoherent Y₁).ι ⋙ fourierMukai f₁ f₃ (fourierMukaiConvolution f₁ f₂ f₃ K K') :=
  have := flat_of_spec_field f₁
  have := flat_of_spec_field f₂
  Functor.isoWhiskerRight (quasiCoherentFourierMukaiCompNatIso f₁ f₂ f₃
    (torIndependent_of_flat_left f₁ f₃) hK hK') (derivedQuasiCoherent Y₃).ι

/-- **The convolution of two kernels whose integral transforms are equivalences** is again such a
kernel ([GL26, Remark 2.27]). -/
theorem IsPartnerKernel.convolution {K : DerivedCategory (pullback f₁ f₂).Modules}
    (hK : IsPartnerKernel f₁ f₂ K) {K' : DerivedCategory (pullback f₂ f₃).Modules}
    (hK' : IsPartnerKernel f₂ f₃ K') :
    IsPartnerKernel f₁ f₃ (fourierMukaiConvolution f₁ f₂ f₃ K K') := by
  have := isNoetherian_of_locallyOfFiniteType f₁
  have := isNoetherian_of_locallyOfFiniteType f₂
  have := isNoetherian_of_locallyOfFiniteType f₃
  have := isNoetherian_of_locallyOfFiniteType (pullback.fst f₁ f₂)
  have := isNoetherian_of_locallyOfFiniteType (pullback.fst f₂ f₃)
  have := isNoetherian_of_locallyOfFiniteType (pullback.fst f₁ f₃)
  have := flat_of_spec_field f₁
  have := flat_of_spec_field f₂
  have hΦ : IsEquivalenceOn (derivedQuasiCoherent Y₁) (derivedQuasiCoherent Y₃)
      (fourierMukai f₁ f₃ (fourierMukaiConvolution f₁ f₂ f₃ K K')) := by
    have h₁ := (isEquivalenceOn_iff_isEquivalence_quasiCoherentFourierMukai f₁ f₂ hK.isQCohAll).1
      hK.isEquivalenceOn
    have h₂ := (isEquivalenceOn_iff_isEquivalence_quasiCoherentFourierMukai f₂ f₃ hK'.isQCohAll).1
      hK'.isEquivalenceOn
    exact (isEquivalenceOn_iff_isEquivalence_quasiCoherentFourierMukai f₁ f₃ _).2
      (Functor.isEquivalence_of_iso (quasiCoherentFourierMukaiCompNatIso f₁ f₂ f₃
        (torIndependent_of_flat_left f₁ f₃) hK.isQCohAll hK'.isQCohAll))
  exact ⟨boundedCoherentDerived_of_isEquivalenceOn f₁ f₃ _
    (isPseudoCoherent_fourierMukaiConvolution f₁ f₂ f₃
      (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ K hK.mem_boundedCoherentDerived)
      (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ K' hK'.mem_boundedCoherentDerived))
    hΦ, hΦ⟩

/-- Let $K$ and $K'$ be kernels whose integral transforms are equivalences.  If the composition of
the integral transforms is isomorphic to the identity on the bounded complexes with coherent
cohomology, then the convolution of $K$ and $K'$ is the structure sheaf of the diagonal. -/
theorem IsPartnerKernel.nonempty_convolution_iso_diagonal
    {K : DerivedCategory (pullback f₁ f₂).Modules} (hK : IsPartnerKernel f₁ f₂ K)
    {K' : DerivedCategory (pullback f₂ f₁).Modules} (hK' : IsPartnerKernel f₂ f₁ K')
    (h : Nonempty ((boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ K ⋙ fourierMukai f₂ f₁ K' ≅
      (boundedCoherentDerived Y₁).ι)) :
    Nonempty (fourierMukaiConvolution f₁ f₂ f₁ K K' ≅
      derivedPushforwardStructureSheaf (pullback.diagonal f₁)) := by
  obtain ⟨i⟩ := h
  exact nonempty_iso_diagonal_of_iso_id f₁ (hK.convolution f₁ f₂ f₁ hK').mem_boundedCoherentDerived
    ⟨(Functor.isoWhiskerLeft (ObjectProperty.ιOfLE (boundedCoherentDerived_le_isQuasicoherent Y₁))
      (fourierMukaiConvolutionCompIso f₁ f₂ f₁ hK.isQCohAll hK'.isQCohAll)).symm ≪≫ i⟩

end Convolution

namespace IsPartnerKernel

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

include hE

/-- **Proposition 3.10 (first isomorphism)** (`prop:inverse-kernels`).

Source statement: "In Setup 3.1, there exist isomorphisms $\mathbf{L}s^\ast E^r \star E \cong
\mathbf{R}(\Delta_{Y_1})_\ast \mathcal{O}_{Y_1}$ and $E \star \mathbf{L}s^\ast E^r \cong
\mathbf{R}(\Delta_{Y_2})_\ast \mathcal{O}_{Y_2}$."

**The inverse kernel**: the convolution $\mathbf{L}s^*E^r \star E$ is isomorphic to
$\mathbf{R}(\Delta_{Y_1})_*\mathcal{O}_{Y_1}$. -/
@[paper Lan26n "prop:inverse-kernels" "(first isomorphism)"]
theorem nonempty_convolution_rightKernel_iso_diagonal :
    Nonempty (fourierMukaiConvolution f₁ f₂ f₁ E (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ≅
      derivedPushforwardStructureSheaf (pullback.diagonal f₁)) :=
  nonempty_convolution_iso_diagonal f₁ f₂ hE hE.swapKernel_rightKernel
    hE.nonempty_quasiInverse_rightKernel_boundedCoherentDerived.1

/-- **Proposition 3.10 (second isomorphism)** (`prop:inverse-kernels`).

Source statement: "In Setup 3.1, there exist isomorphisms $\mathbf{L}s^\ast E^r \star E \cong
\mathbf{R}(\Delta_{Y_1})_\ast \mathcal{O}_{Y_1}$ and $E \star \mathbf{L}s^\ast E^r \cong
\mathbf{R}(\Delta_{Y_2})_\ast \mathcal{O}_{Y_2}$."

**The inverse kernel**: the convolution $E \star \mathbf{L}s^*E^r$ is isomorphic to
$\mathbf{R}(\Delta_{Y_2})_*\mathcal{O}_{Y_2}$. -/
@[paper Lan26n "prop:inverse-kernels" "(second isomorphism)"]
theorem nonempty_rightKernel_convolution_iso_diagonal :
    Nonempty (fourierMukaiConvolution f₂ f₁ f₂ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) E ≅
      derivedPushforwardStructureSheaf (pullback.diagonal f₂)) :=
  nonempty_convolution_iso_diagonal f₂ f₁ hE.swapKernel_rightKernel hE
    hE.nonempty_quasiInverse_rightKernel_boundedCoherentDerived.2

/-- A bounded complex $E'$ with coherent cohomology whose integral transform agrees with $\Phi_E$ on
the bounded complexes with coherent cohomology makes $Y_1$ and $Y_2$ Fourier–Mukai partners. -/
theorem of_iso_on_boundedCoherentDerived {E' : DerivedCategory (pullback f₁ f₂).Modules}
    (hE' : boundedCoherentDerived _ E')
    (i : (boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E' ≅
      (boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E) : IsPartnerKernel f₁ f₂ E' := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have : (boundedCoherentDerived Y₂).IsClosedUnderIsomorphisms :=
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
      (WeakSerre.isWeakSerre_of_isWeakSerreClass _)
  obtain ⟨h, _⟩ := hE.isEquivalenceOn_boundedCoherentDerived
  exact ⟨hE', isEquivalenceOn_derivedQuasiCoherent_fourierMukai f₁ f₂ E' hE'
    (Equivalence.isEquivalenceOn_of_iso ((boundedCoherentDerived Y₂).lift
      ((boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E) fun M ↦ h M.obj M.property) i.symm)⟩

/-- **Proposition 3.11** (`prop:uniqueness`).

Source statement: "In Setup 3.1, let $E^\prime\in D^b_{\operatorname{coh}}(Y_1 \times_k Y_2)$ be
such that the restrictions of $\Phi_{E^\prime}$ and $\Phi_E$ to $D^b_{\operatorname{coh}}(Y_1)$ are
isomorphic. Then $E^\prime$ is isomorphic to $E$."

**The kernel of an equivalence is unique**: a bounded complex $E'$ with coherent cohomology
whose integral transform agrees with $\Phi_E$ on the bounded complexes with coherent cohomology is
isomorphic to $E$. -/
@[paper Lan26n "prop:uniqueness"]
theorem nonempty_iso_of_iso_on_boundedCoherentDerived
    {E' : DerivedCategory (pullback f₁ f₂).Modules} (hE' : boundedCoherentDerived _ E')
    (h : Nonempty ((boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E' ≅
      (boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E)) : Nonempty (E' ≅ E) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  obtain ⟨i⟩ := h
  have := flat_of_spec_field f₁
  have := flat_of_spec_field f₂
  have hE'p := hE.of_iso_on_boundedCoherentDerived hE' i
  have hD := hE.swapKernel_rightKernel
  obtain ⟨_, ⟨j⟩⟩ := hE.nonempty_quasiInverse_rightKernel_boundedCoherentDerived
  obtain ⟨d₁⟩ := hE.nonempty_convolution_rightKernel_iso_diagonal
  obtain ⟨hG, _⟩ := hD.isEquivalenceOn_boundedCoherentDerived
  let G := (boundedCoherentDerived Y₁).lift ((boundedCoherentDerived Y₂).ι ⋙
    fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))) fun M ↦ hG M.obj M.property
  obtain ⟨d₂⟩ := nonempty_convolution_iso_diagonal f₂ f₁ hD hE'p
    ⟨(Functor.isoWhiskerLeft G i :) ≪≫ j⟩
  exact ⟨(diagonalKernelConvolutionIso f₁ f₂ E').symm ≪≫
    fourierMukaiConvolutionCongr f₁ f₁ f₂ d₁.symm (Iso.refl E') ≪≫
    fourierMukaiConvolutionAssocIso hE.isQCohAll hD.isQCohAll hE'p.isQCohAll ≪≫
    fourierMukaiConvolutionCongr f₁ f₂ f₂ (Iso.refl E) d₂ ≪≫
    convolutionDiagonalKernelIso f₁ f₂ E⟩

/-- **Proposition 3.12** (`prop:kernel-duality`).

Source statement: "In Setup 3.1, $E^\ell$ and $E^r$ are isomorphic in $D^b_{\operatorname{coh}}(Y_1
\times_k Y_2)$."

**The two adjoint kernels agree**: $E^\ell$ and $E^r$ are isomorphic. -/
@[paper Lan26n "prop:kernel-duality"]
theorem nonempty_leftKernel_iso_rightKernel :
    Nonempty (leftKernel f₁ f₂ E ≅ rightKernel f₁ f₂ E) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have := isNoetherian_of_locallyOfFiniteType (pullback.fst f₂ f₁)
  obtain ⟨a⟩ := hE.nonempty_adjunction_rightKernel
  obtain ⟨b⟩ := hE.nonempty_adjunction_leftKernel
  have := (isEquivalenceOn_iff_isEquivalence_quasiCoherentFourierMukai f₁ f₂ hE.isQCohAll).1
    hE.isEquivalenceOn
  have := b.isEquivalence_left_of_isEquivalence_right
  let i := b.toEquivalence.symm.toAdjunction.rightAdjointUniq a
  obtain ⟨j⟩ := hE.swapKernel_rightKernel.nonempty_iso_of_iso_on_boundedCoherentDerived
    hE.swapKernel_leftKernel.mem_boundedCoherentDerived
    ⟨Functor.isoWhiskerLeft (ObjectProperty.ιOfLE (boundedCoherentDerived_le_isQuasicoherent Y₂))
      (Functor.isoWhiskerRight i (derivedQuasiCoherent Y₁).ι)⟩
  let s := pullbackSymmetry f₂ f₁
  let e := derivedPullbackCompIsoIdOfCompEqId s.inv s.hom s.inv_hom_id
  exact ⟨(e.app _).symm ≪≫ (derivedPullback s.inv).mapIso j ≪≫ e.app _⟩

end IsPartnerKernel

end DCAG.FieldKernels
