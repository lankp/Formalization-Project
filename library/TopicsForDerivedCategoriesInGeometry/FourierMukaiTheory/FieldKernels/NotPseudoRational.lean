/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Varieties.BirationalForms
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocus
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Defs

import SchemeTheory.MoreOnMorphisms.SyntomicFibres
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.NormalPartner
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.NotNormalPartner

/-!
# Fourier–Mukai partners of normal complete intersections

A normal projective variety with pseudo-rational singularities has only normal Fourier–Mukai
partners given by a kernel which is somewhere supported on a graph.  For Cohen–Macaulay varieties,
and even for local complete intersections, this fails.

## Main results

* `AlgebraicGeometry.Scheme.IsLocalCompleteIntersectionOver.isCohenMacaulay`: a local complete
  intersection over a field is Cohen–Macaulay.
* `DCAG.FieldKernels.exists_isPartnerKernel_not_hasPseudoRationalSingularities`: a normal
  projective surface that is a local complete intersection, does not have pseudo-rational
  singularities and has a partner which is not normal.

## References

* [Stacks Project, Tag 02JN](https://stacks.math.columbia.edu/tag/02JN)

## Tags

Fourier–Mukai partner, normal variety, complete intersection, pseudo-rational singularities
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DCAG.HProjective

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

/-- A local complete intersection over a field is Cohen–Macaulay, by AxiomMath's
`isCohenMacaulay_of_syntomic_over_field`. -/
@[stacks 02JN]
theorem IsLocalCompleteIntersectionOver.isCohenMacaulay {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} [LocallyOfFiniteType f]
    (h : IsLocalCompleteIntersectionOver k f) : IsCohenMacaulay X :=
  isCohenMacaulay_of_syntomic_over_field f (((localCompleteIntersection_tfae k X f).out 1 3).mpr h)

end AlgebraicGeometry.Scheme

namespace DCAG.FieldKernels

/-- **Remark 4.19** (`rem:not-normal`).

Source statement: "By Proposition 4.18, the hypothesis on pseudo-rational singularities in
Theorem 4.17 cannot be replaced by the condition that $Y_1$ is Cohen--Macaulay, or even a local
complete intersection."

By Theorem 4.17 (`isNormal_of_isPartnerKernel`) a Fourier--Mukai partner $Y_2$ of a normal variety
$Y_1$ with pseudo-rational singularities is normal, if a point of $Y_1$ is mapped to a shifted
point. The surfaces of Proposition 4.18 (`exists_isPartnerKernel_isNormal_not_isNormal`) satisfy the
other hypotheses of this theorem, and $Y_1$ is a local complete intersection, hence Cohen--Macaulay,
but $Y_2$ is not normal.  Therefore $Y_1$ does not have pseudo-rational singularities. -/
@[paper Lan26n "rem:not-normal"]
theorem exists_isPartnerKernel_not_hasPseudoRationalSingularities (k : Type u) [Field k]
    [IsAlgClosed k] (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) :
    ∃ (Y₁ Y₂ : Scheme.{u}) (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k)) (_ : IsProper f₁)
      (_ : IsProper f₂) (_ : IsVariety k f₁) (E : DerivedCategory (pullback f₁ f₂).Modules)
      (hE : IsPartnerKernel f₁ f₂ E),
      AlgebraicGeometry.IsProjectiveMorphism f₁ ∧ topologicalKrullDim Y₁ = 2 ∧
      IsNormal Y₁ ∧ Scheme.IsLocalCompleteIntersectionOver k f₁ ∧ IsCohenMacaulay Y₁ ∧
      (hE.pointLocusFst : Set Y₁).Nonempty ∧ ¬ IsNormal Y₂ ∧
      ¬ Scheme.HasPseudoRationalSingularities k f₁ 2 := by
  obtain ⟨Y₁, Y₂, f₁, f₂, _, _, E, hE, ⟨_, hp, hd, hl⟩, -, hn₁, hn₂, hU⟩ :=
    exists_isPartnerKernel_isNormal_not_isNormal k h₂ h₃
  exact ⟨Y₁, Y₂, f₁, f₂, ‹_›, ‹_›, ‹_›, E, hE, hp, hd, hn₁, hl, hl.isCohenMacaulay, hU, hn₂,
    fun h ↦ hn₂ (isNormal_of_isPartnerKernel hE hd h hU).2.1⟩

end DCAG.FieldKernels
