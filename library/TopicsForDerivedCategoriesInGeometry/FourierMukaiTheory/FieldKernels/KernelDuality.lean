/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageBiduality
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.InverseKernels
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.ProperDualizingComplex

/-!
# The kernel of a Fourier–Mukai equivalence and the dualizing complexes

Let $Y_1$ and $Y_2$ be proper schemes over a field $k$, with structure morphisms $f_1$ and $f_2$,
which are Fourier–Mukai partners given by $E$, and let $p_i$ be the projections of
$Y_1 \times_k Y_2$.

## Main results

* `DCAG.FieldKernels.boundedCoherentDerived_tensor`: the complex
  $K \otimes^{\mathbf{L}} \mathbf{L}p^*A$ is bounded with coherent cohomology if $K$ is relatively
  perfect and $A$ is bounded with coherent cohomology.
* `DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingComplex_fst`
  and
  `DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingComplex_snd`:
  the complexes $E \otimes^{\mathbf{L}} \mathbf{L}p_i^*f_i^!\mathcal{O}_{\operatorname{Spec}(k)}$
  are bounded with coherent cohomology.
* `DCAG.FieldKernels.IsPartnerKernel.nonempty_tensor_dualizingComplex_iso`: these two
  complexes are isomorphic.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 08DJ, 0A89, 0AU2.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality
open DCAG.IntegralTransform
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.DerivedTensor.RingedSite
  (canonicalDerivedTensorProduct derivedTensorProductFunctor)
open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

/-- Let $p \colon W \to X$ be a morphism of Noetherian schemes, $K$ a complex on $W$ which is
bounded with coherent cohomology and relatively perfect over $X$, and $A$ a complex on $X$ which is
bounded with coherent cohomology.  Then so is $K \otimes^{\mathbf{L}} \mathbf{L}p^*A$. -/
theorem boundedCoherentDerived_tensor {X W : Scheme.{u}} [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNoetherian W] (p : W ⟶ X) {K : DerivedCategory W.Modules}
    (hK : boundedCoherentDerived W K) (hp : IsRelativelyPerfectOver p K)
    {A : DerivedCategory X.Modules} (hA : boundedCoherentDerived X A) :
    boundedCoherentDerived W
      (((derivedTensorProductFunctor W.toRingedSpace.sheaf).obj K).obj
        ((Scheme.Modules.derivedPullback p).obj A)) := by
  have h := hp.2 A ⟨hA.1, boundedCoherentDerived_le_isQuasicoherent _ A hA⟩
  have hc := RingedSpace.isPseudoCoherent_derivedTensorProduct W.toRingedSpace
    (canonicalDerivedTensorProduct _) K ((Scheme.Modules.derivedPullback p).obj A)
    (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent
      _ K hK)
    (DerivedFibreBetti.isPseudoCoherent_derivedPullback p A
      (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent
        _ A hA))
  exact ⟨h.1, ((isPseudoCoherent_iff_boundedAbove_coherent_homology W ⟨_, h.2⟩).1 hc).2⟩

/-- The complex $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is pseudo-coherent. -/
theorem isPseudoCoherent_dualizingComplex {k : Type u} [Field k] {Z : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian Z] (f : Z ⟶ Spec (.of k)) [IsSeparated f]
    [LocallyOfFiniteType f] :
    RingedSpace.IsPseudoCoherent (X := Z.toRingedSpace) (dualizingComplex f) :=
  isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ _
    (Scheme.boundedCoherentDerived_of_isDualizingComplex (isDualizingComplex_dualizingComplex f))

namespace IsPartnerKernel

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

include hE

/-- The complex $E \otimes^{\mathbf{L}} \mathbf{L}p_1^*A$ is bounded with coherent cohomology if $A$
is. -/
theorem boundedCoherentDerived_tensor_fst {A : DerivedCategory Y₁.Modules}
    (hA : boundedCoherentDerived Y₁ A) :
    boundedCoherentDerived (pullback f₁ f₂)
      (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.fst f₁ f₂)).obj A)) := by
  have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  exact boundedCoherentDerived_tensor _ hE.mem_boundedCoherentDerived hE.isRelativelyPerfectOver.1
    hA

/-- The complex $E \otimes^{\mathbf{L}} \mathbf{L}p_2^*A$ is bounded with coherent cohomology if $A$
is. -/
theorem boundedCoherentDerived_tensor_snd {A : DerivedCategory Y₂.Modules}
    (hA : boundedCoherentDerived Y₂ A) :
    boundedCoherentDerived (pullback f₁ f₂)
      (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.snd f₁ f₂)).obj A)) := by
  have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  exact boundedCoherentDerived_tensor _ hE.mem_boundedCoherentDerived hE.isRelativelyPerfectOver.2
    hA

/-- **Lemma 3.16** (`lem:duality`), the first object.

Source statement: "Assume Setup 3.1. There exists an isomorphism in $D^b_{\operatorname{coh}}(Y_1
\times_k Y_2)$: $E \otimes^{\mathbf{L}} \mathbf{L}(p_1)^\ast (f_1)^!
\mathcal{O}_{\operatorname{Spec}(k)} \cong E \otimes^{\mathbf{L}} \mathbf{L}(p_2)^\ast (f_2)^!
\mathcal{O}_{\operatorname{Spec}(k)}$."

The complex $E \otimes^{\mathbf{L}} \mathbf{L}p_1^*f_1^!\mathcal{O}_{\operatorname{Spec}(k)}$ is
bounded with coherent cohomology. -/
@[paper Lan26n "lem:duality" "(first object)"]
theorem boundedCoherentDerived_tensor_dualizingComplex_fst :
    boundedCoherentDerived _
      (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.fst f₁ f₂).toLRSHom.toShHom).obj (dualizingComplex f₁))) :=
  have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  hE.boundedCoherentDerived_tensor_fst (Scheme.boundedCoherentDerived_of_isDualizingComplex
    (isDualizingComplex_dualizingComplex f₁))

/-- **Lemma 3.16** (`lem:duality`), the second object.

Source statement: "Assume Setup 3.1. There exists an isomorphism in $D^b_{\operatorname{coh}}(Y_1
\times_k Y_2)$: $E \otimes^{\mathbf{L}} \mathbf{L}(p_1)^\ast (f_1)^!
\mathcal{O}_{\operatorname{Spec}(k)} \cong E \otimes^{\mathbf{L}} \mathbf{L}(p_2)^\ast (f_2)^!
\mathcal{O}_{\operatorname{Spec}(k)}$."

The complex $E \otimes^{\mathbf{L}} \mathbf{L}p_2^*f_2^!\mathcal{O}_{\operatorname{Spec}(k)}$ is
bounded with coherent cohomology. -/
@[paper Lan26n "lem:duality" "(second object)"]
theorem boundedCoherentDerived_tensor_dualizingComplex_snd :
    boundedCoherentDerived _
      (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.snd f₁ f₂).toLRSHom.toShHom).obj (dualizingComplex f₂))) :=
  have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  hE.boundedCoherentDerived_tensor_snd (Scheme.boundedCoherentDerived_of_isDualizingComplex
    (isDualizingComplex_dualizingComplex f₂))

/-- **Lemma 3.16** (`lem:duality`), the isomorphism.

Source statement: "Assume Setup 3.1. There exists an isomorphism in $D^b_{\operatorname{coh}}(Y_1
\times_k Y_2)$: $E \otimes^{\mathbf{L}} \mathbf{L}(p_1)^\ast (f_1)^!
\mathcal{O}_{\operatorname{Spec}(k)} \cong E \otimes^{\mathbf{L}} \mathbf{L}(p_2)^\ast (f_2)^!
\mathcal{O}_{\operatorname{Spec}(k)}$."

**The kernel and the dualizing complexes**: there is an isomorphism
$E \otimes^{\mathbf{L}} \mathbf{L}p_1^*f_1^!\mathcal{O}_{\operatorname{Spec}(k)} \cong
E \otimes^{\mathbf{L}} \mathbf{L}p_2^*f_2^!\mathcal{O}_{\operatorname{Spec}(k)}$. -/
@[paper Lan26n "lem:duality" "(isomorphism)"]
theorem nonempty_tensor_dualizingComplex_iso :
    Nonempty (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.fst f₁ f₂).toLRSHom.toShHom).obj (dualizingComplex f₁)) ≅
      ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.snd f₁ f₂).toLRSHom.toShHom).obj (dualizingComplex f₂))) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  let i₁ := dualizingComplexIsoOfIsProper (pullback.fst f₁ f₂) f₁ rfl
  let i₂ := dualizingComplexIsoOfIsProper (pullback.snd f₁ f₂) f₂
    (pullback.condition (f := f₁) (g := f₂)).symm
  obtain ⟨j⟩ := hE.nonempty_leftKernel_iso_rightKernel
  exact Scheme.Hom.nonempty_tensor_derivedPullback_iso_of_relativeDual_iso _ _ _ _
    (isDualizingComplex_of_iso i₁ (isDualizingComplex_dualizingComplex _)) (i₁.symm ≪≫ i₂)
    ⟨hE.mem_boundedCoherentDerived.1.2, hE.mem_boundedCoherentDerived.2⟩ j

end IsPartnerKernel

end DCAG.FieldKernels
