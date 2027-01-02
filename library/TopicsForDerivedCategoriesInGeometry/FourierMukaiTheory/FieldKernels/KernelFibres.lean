/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupportSplitting
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.KernelFibres.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.KernelSupport

/-!
# The fibres of the support of the kernel of a Fourier–Mukai equivalence

Let $Y_1$ and $Y_2$ be proper schemes over an algebraically closed field $k$ which are
Fourier–Mukai partners given by $E$.  For closed points $y$ of $Y_1$ and $y'$ of $Y_2$, let
$\iota_y' \colon Y_2 \to Y_1 \times_k Y_2$ and $\iota_{y'}' \colon Y_1 \to Y_1 \times_k Y_2$ be the
base changes of their inclusions.

## Main definitions

* `DCAG.FieldKernels.swapKernelTransformSkyscraperIso`: the isomorphism
  $\Phi_{\mathbf{L}s^*E^r}(\mathcal{O}_{y'}) \cong \mathbf{L}(\iota_{y'}')^*E^r$.
* `DCAG.FieldKernels.preimageFibreInclusionHomeomorph` and
  `DCAG.FieldKernels.preimageFibreInclusionSndHomeomorph`: the preimage of a subset $Z$ of
  $Y_1 \times_k Y_2$ under $\iota_y'$ or $\iota_{y'}'$ is homeomorphic to the fibre of $Z$.

## Main results

* `DCAG.FieldKernels.IsPartnerKernel.derivedSupp_fourierMukai_skyscraperObj` and
  `DCAG.FieldKernels.IsPartnerKernel.derivedSupp_rightKernel_fourierMukai_skyscraperObj`:
  the supports of the transforms of closed points are the preimages of $\operatorname{Supp}(E)$.
* `DCAG.FieldKernels.IsPartnerKernel.isConnected_preimage_fibreInclusion` and
  `DCAG.FieldKernels.IsPartnerKernel.isConnected_preimage_fibreInclusionSnd`: these sets
  are nonempty and connected.
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback)
open AlgebraicGeometry CategoryTheory Limits
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform
open DCAG.Duality hiding derivedPullback
open DCAG.KunnethLowDegree (flat_of_spec_field)
open DCAG.CompleteIntersection

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))

section Inclusion

variable [LocallyOfFiniteType f₁] {y : Y₁} (hy : IsClosed ({y} : Set Y₁))

/-- The base change of the inclusion of a closed point is a closed immersion. -/
instance isClosedImmersion_fibreInclusion : IsClosedImmersion (fibreInclusion f₁ f₂ hy) := by
  have := LocallyOfFiniteType.jacobsonSpace f₁
  have := isClosed_singleton_iff_isClosedImmersion.1 hy
  have : IsClosedImmersion (pointOfClosedPoint f₁ y hy) := by
    rw [pointOfClosedPoint]
    infer_instance
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_fibreInclusion f₁ f₂ hy).flip this

/-- The range of the base change of the inclusion of $y$ is the fibre over $y$. -/
theorem range_fibreInclusion :
    Set.range (fibreInclusion f₁ f₂ hy) = pullback.fst f₁ f₂ ⁻¹' {y} := by
  have h := isPullback_fibreInclusion f₁ f₂ hy
  rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.2 h.isoPullback.hom.surjective, Set.image_univ, Scheme.Pullback.range_fst]
  congr 1
  ext w
  simp [eq_comm]

/-- **Lemma 3.14 (3, first set and the fibre)** (`lem:fibers`).

Source statement: "The sets $(\iota_y^\prime)^{-1}(\operatorname{Supp}(E))$ and
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$ are nonempty, connected, and homeomorphic
to the fibers of $\operatorname{Supp}(E)$ over $y$ and $y^\prime$."

The preimage of $Z$ under $\iota_y'$ is homeomorphic to the fibre of $Z$ over $y$
([Stacks, Tag 01K1]). -/
@[paper Lan26n "lem:fibers" "(3, first set and the fibre)"]
def preimageFibreInclusionHomeomorph (Z : Set ↥(pullback f₁ f₂)) :
    ↥(fibreInclusion f₁ f₂ hy ⁻¹' Z) ≃ₜ ↥(Z ∩ pullback.fst f₁ f₂ ⁻¹' {y}) :=
  ((fibreInclusion f₁ f₂ hy).isClosedEmbedding.isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr (by rw [Set.image_preimage_eq_inter_range, range_fibreInclusion]))

end Inclusion

section InclusionSnd

variable [LocallyOfFiniteType f₂] {y : Y₂} (hy : IsClosed ({y} : Set Y₂))

/-- The morphism $\iota_y'$ is a section of the first projection. -/
@[reassoc (attr := simp)]
theorem fibreInclusionSnd_fst : fibreInclusionSnd f₁ f₂ hy ≫ pullback.fst f₁ f₂ = 𝟙 Y₁ := by
  simp [fibreInclusionSnd]

/-- The morphism $\iota_y'$ followed by the second projection is constant with value $y$. -/
@[reassoc (attr := simp)]
theorem fibreInclusionSnd_snd :
    fibreInclusionSnd f₁ f₂ hy ≫ pullback.snd f₁ f₂ = f₁ ≫ pointOfClosedPoint f₂ y hy := by
  simp [fibreInclusionSnd]

instance isClosedImmersion_fibreInclusionSnd : IsClosedImmersion (fibreInclusionSnd f₁ f₂ hy) := by
  rw [fibreInclusionSnd]
  infer_instance

/-- The range of the base change of the inclusion of $y$ is the fibre over $y$. -/
theorem range_fibreInclusionSnd :
    Set.range (fibreInclusionSnd f₁ f₂ hy) = pullback.snd f₁ f₂ ⁻¹' {y} := by
  let s := pullbackSymmetry f₂ f₁
  have h : pullback.snd f₁ f₂ = s.inv ≫ pullback.fst f₂ f₁ := by simp [s]
  rw [fibreInclusionSnd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    range_fibreInclusion, h, Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]
  exact s.schemeIsoToHomeo.image_eq_preimage_symm _

/-- **Lemma 3.14 (3, second set and the fibre)** (`lem:fibers`).

Source statement: "The sets $(\iota_y^\prime)^{-1}(\operatorname{Supp}(E))$ and
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$ are nonempty, connected, and homeomorphic
to the fibers of $\operatorname{Supp}(E)$ over $y$ and $y^\prime$."

The preimage of $Z$ under $\iota_{y}'$ is homeomorphic to the fibre of $Z$ over $y$
([Stacks, Tag 01K1]). -/
@[paper Lan26n "lem:fibers" "(3, second set and the fibre)"]
def preimageFibreInclusionSndHomeomorph (Z : Set ↥(pullback f₁ f₂)) :
    ↥(fibreInclusionSnd f₁ f₂ hy ⁻¹' Z) ≃ₜ ↥(Z ∩ pullback.snd f₁ f₂ ⁻¹' {y}) :=
  ((fibreInclusionSnd f₁ f₂ hy).isClosedEmbedding.isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr (by rw [Set.image_preimage_eq_inter_range, range_fibreInclusionSnd]))

/-- **Lemma 3.14 (2, first claim)** (`lem:fibers`).

Source statement: "There exists an isomorphism $\Phi_{\mathbf{L}s^\ast
E^r}(\mathbf{R}(\iota_{y^\prime})_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(y^\prime))}) \cong
\mathbf{L}(\iota_{y^\prime}^\prime)^\ast E^r$, and the support of these objects is the closed
subset $(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$ of $Y_1$."

The transform with kernel $\mathbf{L}s^*A$ of the closed point $y$ of $Y_2$ is the restriction
of $A$ to the fibre over $y$:
$\Phi_{\mathbf{L}s^*A}(\mathcal{O}_{y}) \cong \mathbf{L}(\iota_{y}')^*A$.
The kernel $E^r$ is any $A$. -/
@[paper Lan26n "lem:fibers" "(2, first claim)"]
def swapKernelTransformSkyscraperIso (A : DerivedCategory (pullback f₁ f₂).Modules) :
    (fourierMukai f₂ f₁ (swapKernel f₁ f₂ A)).obj (skyscraperObj Y₂ y) ≅
      (derivedPullback (fibreInclusionSnd f₁ f₂ hy)).obj A :=
  integralTransformSkyscraperIsoFibre f₂ f₁ hy (swapKernel f₁ f₂ A) ≪≫
    (Scheme.Modules.derivedPullbackFactorIso (fibreInclusion f₂ f₁ hy)
      (pullbackSymmetry f₂ f₁).hom _ rfl).app A

end InclusionSnd

namespace IsPartnerKernel

variable {f₁ f₂} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

include hE

section Fst

variable {y : Y₁} (hy : IsClosed ({y} : Set Y₁))

/-- **Lemma 3.14 (1, second claim)** (`lem:fibers`).

Source statement: "There exists an isomorphism $\Phi_E(\mathbf{R}(\iota_y)_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(y))}) \cong \mathbf{L}(\iota_y^\prime)^\ast E$, and the
support of these objects is the closed subset $(\iota_y^\prime)^{-1}(\operatorname{Supp}(E))$ of
$Y_2$."

The support of $\Phi_E(\mathcal{O}_y)$ is $(\iota_y')^{-1}(\operatorname{Supp}(E))$. -/
@[paper Lan26n "lem:fibers" "(1, second claim)"]
theorem derivedSupp_fourierMukai_skyscraperObj :
    Scheme.Modules.derivedSupp ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ y)) =
      fibreInclusion f₁ f₂ hy ⁻¹' Scheme.Modules.derivedSupp E := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have := flat_of_spec_field f₂
  exact (Scheme.Modules.derivedSupp_eq_of_iso
    (integralTransformSkyscraperIsoFibre f₁ f₂ hy E)).trans
    (Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived _
      hE.mem_boundedCoherentDerived)

/-- **Lemma 3.14 (3, first set connected)** (`lem:fibers`).

Source statement: "The sets $(\iota_y^\prime)^{-1}(\operatorname{Supp}(E))$ and
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$ are nonempty, connected, and homeomorphic
to the fibers of $\operatorname{Supp}(E)$ over $y$ and $y^\prime$."

**The fibres of the support**: $(\iota_y')^{-1}(\operatorname{Supp}(E))$ is nonempty and
connected. -/
@[paper Lan26n "lem:fibers" "(3, first set connected)"]
theorem isConnected_preimage_fibreInclusion :
    _root_.IsConnected (fibreInclusion f₁ f₂ hy ⁻¹' Scheme.Modules.derivedSupp E) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  rw [← hE.derivedSupp_fourierMukai_skyscraperObj hy]
  refine Scheme.Modules.isConnected_derivedSupp
    (hE.isEquivalenceOn_boundedCoherentDerived.1 _
      (derivedCategoryBBounded_isCoherent_skyscraperObj y hy))
    (hE.not_isZero_fourierMukai_skyscraperObj hy) fun p hp ↦ ?_
  let := (hE.isField_end_fourierMukai_skyscraperObj hy).toField
  exact IsIdempotentElem.iff_eq_zero_or_one.1 hp

end Fst

section Snd

variable {y : Y₂} (hy : IsClosed ({y} : Set Y₂))

omit [IsAlgClosed k] in
/-- The support of $\mathbf{L}s^*E^r$ is the preimage of the support of $E$. -/
theorem derivedSupp_swapKernel_rightKernel :
    Scheme.Modules.derivedSupp (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) =
      (pullbackSymmetry f₂ f₁).hom ⁻¹' Scheme.Modules.derivedSupp E := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have : AlgebraicGeometry.IsNoetherian (pullback f₂ f₁) :=
    isNoetherian_of_locallyOfFiniteType (pullback.fst f₂ f₁)
  exact (Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived _
    hE.boundedCoherentDerived_rightKernel).trans (by rw [hE.derivedSupp_rightKernel])

/-- **Lemma 3.14 (2, second claim)** (`lem:fibers`).

Source statement: "There exists an isomorphism $\Phi_{\mathbf{L}s^\ast
E^r}(\mathbf{R}(\iota_{y^\prime})_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(y^\prime))}) \cong
\mathbf{L}(\iota_{y^\prime}^\prime)^\ast E^r$, and the support of these objects is the closed
subset $(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$ of $Y_1$."

The support of $\Phi_{\mathbf{L}s^*E^r}(\mathcal{O}_{y})$ is
$(\iota_{y}')^{-1}(\operatorname{Supp}(E))$. -/
@[paper Lan26n "lem:fibers" "(2, second claim)"]
theorem derivedSupp_rightKernel_fourierMukai_skyscraperObj :
    Scheme.Modules.derivedSupp ((fourierMukai f₂ f₁
        (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))).obj (skyscraperObj Y₂ y)) =
      fibreInclusionSnd f₁ f₂ hy ⁻¹' Scheme.Modules.derivedSupp E := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have := flat_of_spec_field f₁
  exact (Scheme.Modules.derivedSupp_eq_of_iso (swapKernelTransformSkyscraperIso f₁ f₂ hy _)).trans
    ((Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived _
      hE.boundedCoherentDerived_rightKernel).trans (by rw [hE.derivedSupp_rightKernel]))

/-- **Lemma 3.14 (3, second set connected)** (`lem:fibers`).

Source statement: "The sets $(\iota_y^\prime)^{-1}(\operatorname{Supp}(E))$ and
$(\iota_{y^\prime}^\prime)^{-1}(\operatorname{Supp}(E))$ are nonempty, connected, and homeomorphic
to the fibers of $\operatorname{Supp}(E)$ over $y$ and $y^\prime$."

**The fibres of the support**: $(\iota_{y}')^{-1}(\operatorname{Supp}(E))$ is nonempty and
connected, for a closed point $y$ of $Y_2$. -/
@[paper Lan26n "lem:fibers" "(3, second set connected)"]
theorem isConnected_preimage_fibreInclusionSnd :
    _root_.IsConnected (fibreInclusionSnd f₁ f₂ hy ⁻¹' Scheme.Modules.derivedSupp E) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have : AlgebraicGeometry.IsNoetherian (pullback f₂ f₁) :=
    isNoetherian_of_locallyOfFiniteType (pullback.fst f₂ f₁)
  have h := hE.swapKernel_rightKernel.isConnected_preimage_fibreInclusion hy
  rwa [hE.derivedSupp_swapKernel_rightKernel] at h

end Snd

end IsPartnerKernel

end DCAG.FieldKernels
