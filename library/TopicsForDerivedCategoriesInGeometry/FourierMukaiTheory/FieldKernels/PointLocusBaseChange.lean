/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteFibreBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.BaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocus
import SchemeTheory.PropertiesOfSchemes.Noetherian

/-!
# The loci of finite fibres and extensions of the base field

Let $Y_1$ and $Y_2$ be proper schemes over a field $k$, let $E$ be the kernel of an equivalence and
let $K$ be an extension field of $k$. The derived pullback $E_K$ of $E$ to
$(Y_1 \times_k Y_2) \times_k \operatorname{Spec}(K)$ is the kernel of an equivalence for the base
changes of $Y_1$ and $Y_2$. The open subschemes $U_1$ and $U_2$ of the points over which
$\operatorname{Supp}(E)$ has finite fibre are compatible with this base change.

## Main results

* `DCAG.FieldKernels.IsPartnerKernel.pointLocusFst_baseChange`,
  `DCAG.FieldKernels.IsPartnerKernel.pointLocusSnd_baseChange`: the loci of $E_K$ are the
  inverse images of the loci of $E$.

## Tags

Fourier–Mukai transform, base change, support
-/

public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback)
open AlgebraicGeometry CategoryTheory Limits
open DCAG.CategoricalPreliminaries

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] {Y₁ Y₂ : Scheme.{u}}
  {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}

/-- The projection from $(Y_1 \times_k Y_2) \times_k \operatorname{Spec}(K)$ to $Y_1 \times_k Y_2$
is the base change of $Y_2 \times_k \operatorname{Spec}(K) \to Y_2$ along the second projection. -/
theorem isPullback_productBaseChangeProj_snd (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k)) :
    IsPullback (productBaseChangeProj K f₁ f₂) (pullback.snd _ _) (pullback.snd f₁ f₂)
      (pullback.fst f₂ (fieldExtensionMap k K)) := by
  refine IsPullback.of_right ?_ (productBaseChangeProj_snd K f₁ f₂)
    (IsPullback.of_hasPullback f₁ f₂)
  rw [productBaseChangeProj_fst, pullback.condition]
  exact (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

namespace IsPartnerKernel

variable [IsProper f₁] [IsProper f₂] {E : DerivedCategory (pullback f₁ f₂).Modules}
  (hE : IsPartnerKernel f₁ f₂ E)

include hE in
/-- The support of the derived pullback of $E$ is the inverse image of the support of $E$. -/
theorem derivedSupp_baseChange :
    Scheme.Modules.derivedSupp ((derivedPullback (productBaseChangeProj K f₁ f₂)).obj E) =
      productBaseChangeProj K f₁ f₂ ⁻¹' Scheme.Modules.derivedSupp E := by
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k (pullback.fst f₁ f₂ ≫ f₁)
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact K
    (pullback.fst (pullback.snd f₁ (fieldExtensionMap k K))
      (pullback.snd f₂ (fieldExtensionMap k K)) ≫ pullback.snd f₁ (fieldExtensionMap k K))
  exact Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived _
    hE.mem_boundedCoherentDerived

include hE in
/-- The derived pullback of $E$ is the kernel of an equivalence for the base changes to $K$. -/
theorem baseChange : IsPartnerKernel (pullback.snd f₁ (fieldExtensionMap k K))
    (pullback.snd f₂ (fieldExtensionMap k K))
      ((derivedPullback (productBaseChangeProj K f₁ f₂)).obj E) :=
  (isPartnerKernel_baseChange (k' := K) f₁ f₂ E hE).2.2

/-- The locus $U_1$ of the base change of $E$ is the inverse image of the locus $U_1$ of $E$. -/
theorem pointLocusFst_baseChange : (hE.baseChange K).pointLocusFst =
    pullback.fst f₁ (fieldExtensionMap k K) ⁻¹ᵁ hE.pointLocusFst :=
  TopologicalSpace.Opens.ext <|
    (congrArg _ (hE.derivedSupp_baseChange K)).trans <|
      Scheme.Hom.finiteFibreLocus_of_isPullback (isPullback_productBaseChangeProj_fst K f₁ f₂)
        (Scheme.Modules.isClosed_derivedSupp hE.mem_boundedCoherentDerived)

/-- The locus $U_2$ of the base change of $E$ is the inverse image of the locus $U_2$ of $E$. -/
theorem pointLocusSnd_baseChange : (hE.baseChange K).pointLocusSnd =
    pullback.fst f₂ (fieldExtensionMap k K) ⁻¹ᵁ hE.pointLocusSnd :=
  TopologicalSpace.Opens.ext <|
    (congrArg _ (hE.derivedSupp_baseChange K)).trans <|
      Scheme.Hom.finiteFibreLocus_of_isPullback (isPullback_productBaseChangeProj_snd K f₁ f₂)
        (Scheme.Modules.isClosed_derivedSupp hE.mem_boundedCoherentDerived)

end IsPartnerKernel

end DCAG.FieldKernels
