/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.DeterminantalPartners.Kernel

/-!
# A normal surface with a partner that is not normal

Normality does not pass to Fourier–Mukai partners: over every algebraically closed field of a
characteristic other than two and three there are two integral projective surfaces, both local
complete intersections, which are Fourier–Mukai partners and of which only one is normal.

## Main results

* `DCAG.FieldKernels.exists_isPartnerKernel_isNormal_not_isNormal`

## References

* [JL22] Q. Jiang, N. C. Leung, *Derived categories of projectivizations and flops*, Theorem 3.1

## Tags

Fourier–Mukai partner, normal scheme, local complete intersection
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.DeterminantalPartners

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

/-- **Proposition 4.18** (`prop:not-normal`).

Source statement: "Let $k$ be an algebraically closed field whose characteristic is neither two nor
three. Then there exist integral projective schemes $Y_1$ and $Y_2$ over $k$ of Krull dimension two
which are Fourier–Mukai partners such that $Y_1$ is normal and $Y_2$ is not normal. In fact, $Y_1$
and $Y_2$ can be chosen to be local complete intersections which are Fourier–Mukai partners given by
a kernel for which the open subset $U_1$ of Proposition 3.15 is nonempty."

**A normal and a non-normal partner.** Projective means that there is a closed immersion into some
$\mathbf{P}^n_k$. The scheme $U_1$ is the open subscheme of the points of $Y_1$ over which the
support of the kernel has finite fibre (`DCAG.FieldKernels.IsPartnerKernel.pointLocusFst`).
-/
@[paper Lan26n "prop:not-normal"]
theorem exists_isPartnerKernel_isNormal_not_isNormal (k : Type u) [Field k] [IsAlgClosed k]
    (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) :
    ∃ (Y₁ Y₂ : Scheme.{u}) (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k))
      (_ : IsProper f₁) (_ : IsProper f₂) (E : DerivedCategory (pullback f₁ f₂).Modules)
      (hE : IsPartnerKernel f₁ f₂ E),
      (IsVariety k f₁ ∧ AlgebraicGeometry.IsProjectiveMorphism f₁ ∧ topologicalKrullDim Y₁ = 2 ∧
        Scheme.IsLocalCompleteIntersectionOver k f₁) ∧
      (IsVariety k f₂ ∧ AlgebraicGeometry.IsProjectiveMorphism f₂ ∧ topologicalKrullDim Y₂ = 2 ∧
        Scheme.IsLocalCompleteIntersectionOver k f₂) ∧
      IsNormal Y₁ ∧ ¬ IsNormal Y₂ ∧ (hE.pointLocusFst : Set Y₁).Nonempty := by
  obtain ⟨_, hd₁, hc₁⟩ := isIntegral_and_isLocalCompleteIntersectionOver_first k h₂ h₃
  obtain ⟨_, hd₂, hc₂⟩ := isIntegral_and_isLocalCompleteIntersectionOver_second k h₂ h₃
  obtain ⟨y, hy⟩ := exists_finite_derivedSupp_partnerKernel_inter k h₂
  have hE := isPartnerKernel_partnerKernel k h₂ h₃
  exact ⟨_, _, firstMorphism k, secondMorphism k, inferInstance, inferInstance, _, hE,
    ⟨{}, isHProjective_structureMorphism _, hd₁, hc₁⟩,
    ⟨{}, isHProjective_structureMorphism _, hd₂, hc₂⟩, isNormal_first k h₂ h₃,
    not_isNormal_second k h₂ h₃, y, hE.mem_pointLocusFst.2 hy⟩

end DCAG.FieldKernels
