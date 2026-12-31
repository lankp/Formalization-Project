/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.FiniteFibreLocus
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.KernelFibres
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocus.Defs
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperCriterion
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperIso

/-!
# The locus where a Fourier–Mukai equivalence maps points to points

Let $Y_1$ and $Y_2$ be proper schemes over an algebraically closed field $k$ which are
Fourier–Mukai partners given by $E$.  Let $U_i$ be the set of the points of $Y_i$ over which
$\operatorname{Supp}(E)$ has finite fibre.

## Main results

* `DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusFst_iff`: a closed point $y$ of $Y_1$
  belongs to $U_1$ if and only if $\Phi_E(\mathcal{O}_y)$ is a shift of the structure sheaf of a
  closed point of $Y_2$.
* `DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusSnd_iff`: the same for $U_2$ and the
  kernel $\mathbf{L}s^*E^r$.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform
open DCAG.Duality
open DCAG.CompleteIntersection

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels.IsPartnerKernel

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

omit [IsProper f₁] in
/-- A point $y$ of $Y_1$ lies in $U_1$ exactly if $\operatorname{Supp}(E) \cap p_1^{-1}(y)$ is
finite. -/
theorem mem_pointLocusFst {y : Y₁} : y ∈ hE.pointLocusFst ↔
    (Scheme.Modules.derivedSupp E ∩ pullback.fst f₁ f₂ ⁻¹' {y}).Finite := .rfl

omit [IsProper f₂] in
/-- A point $y$ of $Y_2$ lies in $U_2$ exactly if $\operatorname{Supp}(E) \cap p_2^{-1}(y)$ is
finite. -/
theorem mem_pointLocusSnd {y : Y₂} : y ∈ hE.pointLocusSnd ↔
    (Scheme.Modules.derivedSupp E ∩ pullback.snd f₁ f₂ ⁻¹' {y}).Finite := .rfl

include hE in
/-- A subset of $\operatorname{Supp}(E)$ is finite if and only if the corresponding subset of
$\operatorname{Supp}(\mathbf{L}s^*E^r)$ is. -/
theorem finite_derivedSupp_swapKernel_rightKernel_inter_iff {S : Set ↥(pullback f₂ f₁)}
    {T : Set ↥(pullback f₁ f₂)} (h : (pullbackSymmetry f₂ f₁).hom ⁻¹' T = S) :
    (Scheme.Modules.derivedSupp (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ∩ S).Finite ↔
      (Scheme.Modules.derivedSupp E ∩ T).Finite := by
  have hs := (pullbackSymmetry f₂ f₁).hom.homeomorph.bijective
  rw [← h, hE.derivedSupp_swapKernel_rightKernel, ← Set.preimage_inter]
  exact ⟨fun h ↦ h.of_preimage hs.2, fun h ↦ h.preimage hs.1.injOn⟩

/-- The locus $U_2$ of $E$ is the locus $U_1$ of the kernel $\mathbf{L}s^*E^r$. -/
theorem pointLocusFst_swapKernel_rightKernel :
    hE.swapKernel_rightKernel.pointLocusFst = hE.pointLocusSnd := by
  ext y
  refine hE.finite_derivedSupp_swapKernel_rightKernel_inter_iff ?_
  rw [← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base,
    pullbackSymmetry_hom_comp_snd]

/-- The locus $U_1$ of $E$ is the locus $U_2$ of the kernel $\mathbf{L}s^*E^r$. -/
theorem pointLocusSnd_swapKernel_rightKernel :
    hE.swapKernel_rightKernel.pointLocusSnd = hE.pointLocusFst := by
  ext y
  refine hE.finite_derivedSupp_swapKernel_rightKernel_inter_iff ?_
  rw [← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base,
    pullbackSymmetry_hom_comp_fst]

variable [IsAlgClosed k]

/-- **Proposition 3.15 (1, second claim)** (`prop:locus`).

Source statement: "A closed point $y$ of $Y_1$ lies in $U_1$ if, and only if,
$\Phi_E(\mathbf{R}(\iota_y)_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(y))})$ is isomorphic to a
shift of the skyscraper sheaf of a closed point of $Y_2$."

**The points of $U_1$**: for a closed point $y$ of $Y_1$, the fibre of
$\operatorname{Supp}(E)$ over $y$ is finite if and only if $\Phi_E(\mathcal{O}_y)$ is a shift of the
structure sheaf of a closed point of $Y_2$. -/
@[paper Lan26n "prop:locus" "(1, second claim)"]
theorem mem_pointLocusFst_iff {y : Y₁} (hy : IsClosed ({y} : Set Y₁)) :
    y ∈ hE.pointLocusFst ↔ ∃ y' : Y₂, IsClosed ({y'} : Set Y₂) ∧ ∃ m : ℤ,
      Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ y) ≅ (skyscraperObj Y₂ y')⟦m⟧) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have := LocallyOfFiniteType.jacobsonSpace f₂
  have hb := hE.isEquivalenceOn_boundedCoherentDerived.1 _
    (derivedCategoryBBounded_isCoherent_skyscraperObj y hy)
  have hs := hE.derivedSupp_fourierMukai_skyscraperObj hy
  have hfin : y ∈ hE.pointLocusFst ↔ (Scheme.Modules.derivedSupp
      ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ y))).Finite := by
    rw [hs, mem_pointLocusFst, Set.Finite, Set.Finite,
      (preimageFibreInclusionHomeomorph f₁ f₂ hy _).toEquiv.finite_iff]
  rw [hfin]
  constructor
  · exact fun h ↦ Scheme.Modules.exists_iso_skyscraperObj_shift _ hb
      (hE.not_isZero_fourierMukai_skyscraperObj hy) h
      (fun x hx ↦ (Scheme.Modules.isClosed_derivedSupp hb).isClosed_singleton_of_finite h hx)
      (fun i hi g ↦ hE.eq_zero_of_hom_fourierMukai_skyscraperObj_shift hy hi g)
      (hE.isField_end_fourierMukai_skyscraperObj hy)
  · rintro ⟨y', hy', m, ⟨e⟩⟩
    rw [Scheme.Modules.derivedSupp_eq_of_iso e, Scheme.Modules.derivedSupp_shift,
      CompleteIntersection.derivedSupp_skyscraperObj hy']
    exact Set.finite_singleton _

/-- **Proposition 3.15 (1, last claim)** (`prop:locus`).

Source statement: "Similarly, a closed point $y^\prime$ of $Y_2$ lies in $U_2$ if, and only if,
$\Phi_{\mathbf{L}s^\ast E^r}(\mathbf{R}(\iota_{y^\prime})_\ast
\mathcal{O}_{\operatorname{Spec}(\kappa(y^\prime))})$ is isomorphic to a shift of the skyscraper
sheaf of a closed point of $Y_1$."

**The points of $U_2$**: for a closed point $y$ of $Y_2$, the fibre of
$\operatorname{Supp}(E)$ over $y$ is finite if and only if
$\Phi_{\mathbf{L}s^*E^r}(\mathcal{O}_y)$ is a shift of the structure sheaf of a closed point of
$Y_1$. -/
@[paper Lan26n "prop:locus" "(1, last claim)"]
theorem mem_pointLocusSnd_iff {y : Y₂} (hy : IsClosed ({y} : Set Y₂)) :
    y ∈ hE.pointLocusSnd ↔ ∃ y' : Y₁, IsClosed ({y'} : Set Y₁) ∧ ∃ m : ℤ,
      Nonempty ((fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))).obj
        (skyscraperObj Y₂ y) ≅ (skyscraperObj Y₁ y')⟦m⟧) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have : AlgebraicGeometry.IsNoetherian (pullback f₂ f₁) :=
    isNoetherian_of_locallyOfFiniteType (pullback.fst f₂ f₁)
  rw [← pointLocusFst_swapKernel_rightKernel]
  exact hE.swapKernel_rightKernel.mem_pointLocusFst_iff hy

end DCAG.FieldKernels.IsPartnerKernel
