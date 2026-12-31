/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.ToricSchemes.SmoothTorus
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocus

import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.ToricSchemes.CanonicalDegree
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Lichtenbaum.NoProperComponent
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingSheafForms
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.CurvesThroughPoint

/-!
# The torus of a toric variety with a Fourier–Mukai partner

Let $Y_1$ be a proper normal toric variety over an algebraically closed field, with torus $T$, and
let $E$ be the kernel of an equivalence with the derived category of a proper scheme $Y_2$.  Then
$T$ is contained in the open subset of $Y_1$ over which $\operatorname{Supp}(E)$ has finite fibres.

## Main results

* `DCAG.Toric.opensRange_le_pointLocusFst`.

## Tags

toric variety, torus, Fourier–Mukai kernel
-/

public section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality TopologicalSpace
open DCAG.FieldKernels

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.Toric

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}

/-- **Proposition 5.9** (`prop:torus`): **the torus lies in the locus of finite fibres.**  If $Y_1$
is a proper toric variety over an algebraically closed field with torus $T$ and $E$ is the kernel of
an equivalence with a proper scheme, then the support of $E$ has finite fibres over the points of
$T$.

Source statement: "Assume Setup 3.1 where $k$ is algebraically closed and $Y_1$ is a toric variety
with torus $T$. Then $T$ is contained in the open subset $U_1$ of Proposition 3.15."

Here $U_1$ is `hE.pointLocusFst`, and $T$ is the image of the open immersion `i`. -/
@[paper Lan26n "prop:torus"]
theorem opensRange_le_pointLocusFst (hE : IsPartnerKernel f₁ f₂ E) {T : Over (Spec (.of k))}
    [GrpObj T] [IsSplitTorus k T] [ModObj T (Over.mk f₁)] (i : T ⟶ Over.mk f₁)
    [h : IsToricVariety i] : i.left.opensRange ≤ hE.pointLocusFst := by
  have ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have : IsOpenImmersion i.left := h.toIsOpenImmersion
  have : IsIntegral Y₁ := inferInstanceAs (IsIntegral (Over.mk f₁).left)
  have : IsNormal Y₁ := inferInstanceAs (IsNormal (Over.mk f₁).left)
  have : IsProper (Over.mk f₁).hom := inferInstanceAs (IsProper f₁)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, topologicalKrullDim Y₁ = d :=
    DCAG.Duality.Lichtenbaum.exists_topologicalKrullDim_eq_natCast k f₁
  obtain ⟨e⟩ := nonempty_dualizingSheaf_iso_canonicalForms f₁ hd
  have := LocallyOfFiniteType.jacobsonSpace f₁
  have key (y : Y₁) (hy : IsClosed ({y} : Set Y₁)) (hyT : y ∈ i.left.opensRange) :
      y ∈ hE.pointLocusFst := by
    have : IsRegularLocalRing (Y₁.presheaf.stalk y) :=
      isRegularLocalRing_stalk_of_mem_opensRange i hyT
    refine hE.mem_pointLocusFst_of_forall_degree_ne_zero hy
      (Dualizing.IsRegularLocalRing.isGorensteinLocalRing _) fun C g _ hg hC _ L _ ⟨eL⟩ ↦ ?_
    have : IsCurve k (g ≫ (Over.mk f₁).hom) := hg
    obtain ⟨x, rfl⟩ := hC
    exact (invertibleCurveDegree_neg_of_derivedPullbackModules_iso (Z := Over.mk f₁) i hd e g L eL
      hyT).ne
  let U : Y₁.Opens := i.left.opensRange
  by_contra hT
  obtain ⟨y, hyT, hy⟩ := IsConcreteLE.not_le_iff_exists.1 hT
  obtain ⟨z, ⟨hzT, hz⟩, hzc⟩ := nonempty_inter_closedPoints (X := Y₁)
    (Z := (U : Set Y₁) ∩ (hE.pointLocusFst : Set Y₁)ᶜ) ⟨y, hyT, hy⟩
    (U.isOpen.isLocallyClosed.inter
      hE.pointLocusFst.isOpen.isClosed_compl.isLocallyClosed)
  exact hz (key z hzc hzT)

end DCAG.Toric
