/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTensorResidueField
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.KernelDuality

/-!
# Gorenstein points on the support of the kernel of an equivalence

Let $Y_1$ and $Y_2$ be proper schemes over a field and $E$ the kernel of an equivalence.  At a
closed point $v$ of $\operatorname{Supp}(E)$ the scheme $Y_1$ is Gorenstein at $p_1(v)$ if and only
if $Y_2$ is Gorenstein at $p_2(v)$, and then the two local rings have the same dimension.

## Main results

* `DCAG.FieldKernels.IsPartnerKernel.isGorensteinLocalRing_iff_of_mem_derivedSupp`
* `DCAG.FieldKernels.IsPartnerKernel.ringKrullDim_stalk_eq_of_mem_derivedSupp`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0BCC.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality
open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent)
open AlgebraicGeometry.Scheme.Modules

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace DCAG.FieldKernels.IsPartnerKernel

variable {k : Type u} [Field k]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
  {v : ↥(pullback f₁ f₂)} (hv : v ∈ derivedSupp E)

include hE hv

/-- At a point $v$ of the support of the kernel of an equivalence,
$(f_1^!\mathcal{O}_{\operatorname{Spec}(k)})_{p_1(v)} \cong \mathcal{O}_{Y_1, p_1(v)}[n]$ if and
only if
$(f_2^!\mathcal{O}_{\operatorname{Spec}(k)})_{p_2(v)} \cong \mathcal{O}_{Y_2, p_2(v)}[n]$. -/
theorem nonempty_derivedStalk_iso_shift_iff (n : ℤ) :
    Nonempty ((derivedStalkFunctor (pullback.fst f₁ f₂ v)).obj (dualizingComplex f₁) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of
        (Y₁.presheaf.stalk (pullback.fst f₁ f₂ v))
        (Y₁.presheaf.stalk (pullback.fst f₁ f₂ v))))⟦n⟧) ↔
    Nonempty ((derivedStalkFunctor (pullback.snd f₁ f₂ v)).obj (dualizingComplex f₂) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of
        (Y₂.presheaf.stalk (pullback.snd f₁ f₂ v))
        (Y₂.presheaf.stalk (pullback.snd f₁ f₂ v))))⟦n⟧) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have h := isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ E hE.mem_boundedCoherentDerived
  obtain ⟨t⟩ := hE.nonempty_tensor_dualizingComplex_iso
  exact ⟨fun ⟨e⟩ ↦ nonempty_derivedStalk_iso_shift_of_twist_iso (pullback.fst f₁ f₂)
      (pullback.snd f₁ f₂) h (isPseudoCoherent_dualizingComplex f₂) t hv n e,
    fun ⟨e⟩ ↦ nonempty_derivedStalk_iso_shift_of_twist_iso (pullback.snd f₁ f₂)
      (pullback.fst f₁ f₂) h (isPseudoCoherent_dualizingComplex f₁) t.symm hv n e⟩

/-- **Corollary 3.17 (first claim)** (`cor:gorenstein`).

Source statement: "Then $Y_1$ is Gorenstein at $p_1(v)$ if, and only if, $Y_2$ is Gorenstein at
$p_2(v)$."

**Gorenstein points.**  At a point $v$ of the support of the kernel of an equivalence, $Y_1$ is
Gorenstein at $p_1(v)$ if and only if $Y_2$ is Gorenstein at $p_2(v)$.
The point $v$ is not assumed to be closed. -/
@[paper Lan26n "cor:gorenstein" "(first claim)"]
theorem isGorensteinLocalRing_iff_of_mem_derivedSupp :
    have := isNoetherian_of_locallyOfFiniteType f₁
    have := isNoetherian_of_locallyOfFiniteType f₂
    Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk (pullback.fst f₁ f₂ v)) ↔
      Dualizing.IsGorensteinLocalRing (Y₂.presheaf.stalk (pullback.snd f₁ f₂ v)) :=
  have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  (isGorensteinLocalRing_stalk_iff_exists_iso_shift f₁ _).trans
    ((exists_congr fun n ↦ hE.nonempty_derivedStalk_iso_shift_iff hv n).trans
      (isGorensteinLocalRing_stalk_iff_exists_iso_shift f₂ _).symm)

/-- **Corollary 3.17 (last claim)** (`cor:gorenstein`).

Source statement: "In this case, the local rings $\mathcal{O}_{Y_1,p_1(v)}$ and
$\mathcal{O}_{Y_2,p_2(v)}$ have the same Krull dimension."

At a closed point $v$ of the support of the kernel of an equivalence such that $Y_1$ is
Gorenstein at $p_1(v)$, the local rings of $Y_1$ at $p_1(v)$ and of $Y_2$ at $p_2(v)$ have the same
dimension. -/
@[paper Lan26n "cor:gorenstein" "(last claim)"]
theorem ringKrullDim_stalk_eq_of_mem_derivedSupp (hvc : IsClosed ({v} : Set ↥(pullback f₁ f₂)))
    (hG : have := isNoetherian_of_locallyOfFiniteType f₁
      Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk (pullback.fst f₁ f₂ v))) :
    ringKrullDim (Y₁.presheaf.stalk (pullback.fst f₁ f₂ v)) =
      ringKrullDim (Y₂.presheaf.stalk (pullback.snd f₁ f₂ v)) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  obtain ⟨n, ⟨e₁⟩⟩ := (isGorensteinLocalRing_stalk_iff_exists_iso_shift f₁ _).1 hG
  obtain ⟨e₂⟩ := (hE.nonempty_derivedStalk_iso_shift_iff hv n).1 ⟨e₁⟩
  have h₁ : IsClosed ({pullback.fst f₁ f₂ v} : Set Y₁) := by
    simpa using (pullback.fst f₁ f₂).isClosedMap _ hvc
  have h₂ : IsClosed ({pullback.snd f₁ f₂ v} : Set Y₂) := by
    simpa using (pullback.snd f₁ f₂).isClosedMap _ hvc
  obtain ⟨d₁, hd₁, rfl⟩ := ringKrullDim_stalk_eq_of_iso_shift f₁ h₁ e₁
  obtain ⟨d₂, hd₂, h⟩ := ringKrullDim_stalk_eq_of_iso_shift f₂ h₂ e₂
  rw [hd₁, hd₂, Int.natCast_inj.1 h]

end DCAG.FieldKernels.IsPartnerKernel
