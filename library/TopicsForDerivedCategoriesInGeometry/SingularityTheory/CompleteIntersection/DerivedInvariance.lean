/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Linear
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Basic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Criterion

/-!
# Local complete intersections are derived invariant

Let $Y_1$ and $Y_2$ be proper schemes over a field $k$.  By the criterion
`DCAG.CompleteIntersection.isLocalCompleteIntersection_tfae`, being a local complete
intersection is a property of the $k$-linear category $D^b_{\mathrm{coh}}$ with its shift.  Hence it
is invariant under exact $k$-linear equivalences, and it passes from $Y_2$ to $Y_1$ along an exact
fully faithful $k$-linear functor $D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$.

## Main results

* `DCAG.CompleteIntersection.isLocalCompleteIntersection_iff_of_isEquivalence`: being a local
  complete intersection is invariant under exact linear equivalences of `D^b_coh`, for proper
  schemes over a field ([Lan26l, Theorem 1.2]).
* `DCAG.CompleteIntersection.isTriangulated_and_linear_fourierMukaiOn`,
  `DCAG.CompleteIntersection.isLocalCompleteIntersection_iff_of_areFourierMukaiPartners`:
  [Lan26l, Remark 6.1], the case of Fourier–Mukai partners.
* `DCAG.CompleteIntersection.isLocalCompleteIntersection_of_fullyFaithful`: if `D^b_coh(Y₁)` embeds
  in `D^b_coh(Y₂)` and `Y₂` is a local complete intersection, so is `Y₁` ([Lan26l, Corollary 1.4]).

## Implementation notes

$D^b_{\mathrm{coh}}(Y)$ is AxiomMath's `AlgebraicGeometry.BoundedCoherentDerived`, a full
subcategory of the derived category of `Y.Modules`; its $k$-linear structure is induced by
`AlgebraicGeometry.modulesLinearOverField`.  An exact functor is one with
`CategoryTheory.Functor.CommShift` and `CategoryTheory.Functor.IsTriangulated`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Theorem 1.2,
  Corollary 1.4 and Remark 6.1.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.CompleteIntersection

variable (k : Type u) [Field k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))

/-- For a fully faithful $k$-linear functor $\Phi$ commuting with the shifts, the isomorphisms
$\operatorname{Hom}(A, A[n]) \cong \operatorname{Hom}(\Phi(A), \Phi(A)[n])$ show that the dimensions
of the one side have polynomial growth if and only if those of the other side have. -/
theorem hasPolynomialExtGrowth_boundedCoherentDerived_map_iff
    (Φ : BoundedCoherentDerived Y₁ ⥤ BoundedCoherentDerived Y₂) [Φ.Additive] [Φ.CommShift ℤ]
    [Φ.Full] [Φ.Faithful]
    (hΦ : letI := modulesLinearOverField k f₁
      letI := modulesLinearOverField k f₂
      Φ.Linear k)
    (A : BoundedCoherentDerived Y₁) :
    letI := modulesLinearOverField k f₁
    letI := modulesLinearOverField k f₂
    HasPolynomialExtGrowth k (Φ.obj A).obj (Φ.obj A).obj ↔
      HasPolynomialExtGrowth k A.obj A.obj := by
  let _ := modulesLinearOverField k f₁
  let _ := modulesLinearOverField k f₂
  have := hΦ
  exact (hasPolynomialExtGrowth_map_iff k (boundedCoherentDerived Y₂).ι (Φ.obj A) (Φ.obj A)).trans
    ((hasPolynomialExtGrowth_map_iff k Φ A A).trans
      (hasPolynomialExtGrowth_map_iff k (boundedCoherentDerived Y₁).ι A A).symm)

variable [IsProper f₁] [IsProper f₂]

/-- One direction of [Lan26l, Theorem 1.2]: for proper schemes $Y_1$ and $Y_2$ over a field $k$, if
$\Phi \colon D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$ is a $k$-linear equivalence
commuting with the shifts and $Y_1$ is a local complete intersection, then so is $Y_2$. -/
theorem isLocalCompleteIntersection_of_isEquivalence
    (Φ : BoundedCoherentDerived Y₁ ⥤ BoundedCoherentDerived Y₂) [Φ.Additive] [Φ.CommShift ℤ]
    [Φ.IsEquivalence]
    (hΦ : letI := modulesLinearOverField k f₁
      letI := modulesLinearOverField k f₂
      Φ.Linear k)
    (h : haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
      Y₁.IsLocalCompleteIntersection) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
    Y₂.IsLocalCompleteIntersection := by
  refine ((isLocalCompleteIntersection_tfae k f₂).out 1 2).2 fun A hA ↦ ?_
  let A' := Φ.objPreimage ⟨A, hA⟩
  have h₁ := ((isLocalCompleteIntersection_tfae k f₁).out 1 2).1 h
  let _ := modulesLinearOverField k f₂
  let e : (Φ.obj A').obj ≅ A :=
    (boundedCoherentDerived Y₂).ι.mapIso (Φ.objObjPreimageIso ⟨A, hA⟩)
  exact (hasPolynomialExtGrowth_congr fun n ↦ Linear.homCongr k e
    ((shiftFunctor (DerivedCategory Y₂.Modules) (n : ℤ)).mapIso e)).1
      ((hasPolynomialExtGrowth_boundedCoherentDerived_map_iff k f₁ f₂ Φ hΦ A').2
        (h₁ _ A'.property))

/-- **Theorem 1.2** (`thm:lci`).  Let $Y_1$ and $Y_2$ be proper schemes over a field $k$ and
$D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$ an exact $k$-linear equivalence.  Then $Y_1$
is a local complete intersection if and only if $Y_2$ is.

Source statement: Let $k$ be a field. Consider proper $k$-schemes $Y_1$ and $Y_2$. Suppose there
exists an exact $k$-linear equivalence $D^b_{\operatorname{coh}}(Y_1)\to
D^b_{\operatorname{coh}}(Y_2)$. Then $Y_1$ is a local complete intersection if, and only if, $Y_2$
is such. -/
@[paper Lan26l "thm:lci"]
theorem isLocalCompleteIntersection_iff_of_isEquivalence
    (Φ : BoundedCoherentDerived Y₁ ⥤ BoundedCoherentDerived Y₂) [Φ.CommShift ℤ]
    [Φ.IsTriangulated] [Φ.IsEquivalence]
    (hΦ : letI := modulesLinearOverField k f₁
      letI := modulesLinearOverField k f₂
      Φ.Linear k) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
    Y₁.IsLocalCompleteIntersection ↔ Y₂.IsLocalCompleteIntersection := by
  refine ⟨isLocalCompleteIntersection_of_isEquivalence k f₁ f₂ Φ hΦ, ?_⟩
  let _ := modulesLinearOverField k f₁
  let _ := modulesLinearOverField k f₂
  have := hΦ
  have : Φ.asEquivalence.functor.CommShift ℤ := ‹Φ.CommShift ℤ›
  have : Φ.asEquivalence.functor.Linear k := hΦ
  have : Φ.asEquivalence.functor.Additive := inferInstanceAs Φ.Additive
  have := Φ.asEquivalence.commShiftInverse ℤ
  exact isLocalCompleteIntersection_of_isEquivalence k f₂ f₁ Φ.asEquivalence.inverse inferInstance

omit [IsProper f₁] [IsProper f₂] in
/-- **Remark 6.1** (`rmk:general`), first sentence.  Let $Y_1$ and $Y_2$ be schemes over a field
$k$, not necessarily proper, and $E \in D(Y_1 \times_k Y_2)$ a kernel whose integral transform maps
$D^b_{\mathrm{coh}}(Y_1)$ to $D^b_{\mathrm{coh}}(Y_2)$.  Then the induced functor
$D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$ is exact, by Stacks, Tag 0FYQ (AxiomMath's
`AlgebraicGeometry.isTriangulated_fourierMukaiOn`), and $k$-linear, by AxiomMath's
`AlgebraicGeometry.fourierMukai_linear`.

Source statement: If $Y_1$ and $Y_2$ are Fourier--Mukai partners over $k$, the corresponding
integral transform induces an exact $k$-linear equivalence on the bounded derived categories with
coherent cohomology.

The printed statement is the case of the kernels of Fourier–Mukai partners: those in
$D^b_{\mathrm{coh}}$ whose induced functor is an equivalence. -/
@[paper Lan26l "rmk:general" "(the induced equivalence)"]
theorem isTriangulated_and_linear_fourierMukaiOn
    (E : DerivedCategory (Limits.pullback f₁ f₂).Modules)
    (hE : ∀ M : BoundedCoherentDerived Y₁,
      boundedCoherentDerived Y₂ ((fourierMukai f₁ f₂ E).obj M.obj)) :
    (fourierMukaiOn f₁ f₂ E _ _ hE).IsTriangulated ∧
      (letI := modulesLinearOverField k f₁
       letI := modulesLinearOverField k f₂
       (fourierMukaiOn f₁ f₂ E _ _ hE).Linear k) := by
  refine ⟨inferInstance, ?_⟩
  let _ := modulesLinearOverField k f₁
  let _ := modulesLinearOverField k f₂
  have : (fourierMukai f₁ f₂ E).Linear k := fourierMukai_linear k (Over.mk f₁) (Over.mk f₂) E
  exact ⟨fun φ r ↦ (boundedCoherentDerived Y₂).ι.map_injective
    ((fourierMukai f₁ f₂ E).map_smul r φ.hom)⟩

omit [IsProper f₁] [IsProper f₂] in
/-- For schemes $Y_1$ and $Y_2$ over a field $k$ that are Fourier–Mukai partners over $k$, there is
a kernel in $D^b_{\mathrm{coh}}(Y_1 \times_k Y_2)$ whose integral transform induces an exact
$k$-linear equivalence $D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$
(`isTriangulated_and_linear_fourierMukaiOn`). -/
theorem exists_linear_equivalence_fourierMukaiOn (h : AreFourierMukaiPartners f₁ f₂) :
    ∃ E : DerivedCategory (Limits.pullback f₁ f₂).Modules, boundedCoherentDerived _ E ∧
      ∃ hE : ∀ M : BoundedCoherentDerived Y₁,
        boundedCoherentDerived Y₂ ((fourierMukai f₁ f₂ E).obj M.obj),
        (fourierMukaiOn f₁ f₂ E _ _ hE).IsTriangulated ∧
          (fourierMukaiOn f₁ f₂ E _ _ hE).IsEquivalence ∧
          (letI := modulesLinearOverField k f₁
           letI := modulesLinearOverField k f₂
           (fourierMukaiOn f₁ f₂ E _ _ hE).Linear k) := by
  obtain ⟨E, hE, hΦ, hE'⟩ := areFourierMukaiPartners_iff.1 h
  obtain ⟨h₁, h₂⟩ := isTriangulated_and_linear_fourierMukaiOn k f₁ f₂ E hΦ
  exact ⟨E, hE, hΦ, h₁, hE', h₂⟩

/-- **Remark 6.1** (`rmk:general`).  Let $Y_1$ and $Y_2$ be proper schemes over a field $k$ that are
Fourier–Mukai partners over $k$.  Then $Y_1$ is a local complete intersection if and only if $Y_2$
is, by Theorem 1.2 and the induced equivalence (`exists_linear_equivalence_fourierMukaiOn`).

Source statement: If $Y_1$ and $Y_2$ are Fourier--Mukai partners over $k$, the corresponding
integral transform induces an exact $k$-linear equivalence on the bounded derived categories with
coherent cohomology. Hence, Theorem 1.2 applies, answering Question 1.1 positively. -/
@[paper Lan26l "rmk:general"]
theorem isLocalCompleteIntersection_iff_of_areFourierMukaiPartners
    (h : AreFourierMukaiPartners f₁ f₂) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
    Y₁.IsLocalCompleteIntersection ↔ Y₂.IsLocalCompleteIntersection := by
  obtain ⟨E, -, hE, _, _, hΦ⟩ := exists_linear_equivalence_fourierMukaiOn k f₁ f₂ h
  exact isLocalCompleteIntersection_iff_of_isEquivalence k f₁ f₂ (fourierMukaiOn f₁ f₂ E _ _ hE) hΦ

/-- **Corollary 1.4** (`cor:lci_visitor`).  Let $Y_1$ and $Y_2$ be proper schemes over a field $k$
and $D^b_{\mathrm{coh}}(Y_1) \to D^b_{\mathrm{coh}}(Y_2)$ an exact fully faithful $k$-linear
functor.  If $Y_2$ is a local complete intersection, then so is $Y_1$.

Source statement: Let $k$ be a field. Consider proper $k$-schemes $Y_1$ and $Y_2$. Suppose there
exists an exact fully faithful $k$-linear functor $D^b_{\operatorname{coh}}(Y_1)\to
D^b_{\operatorname{coh}}(Y_2)$. If $Y_2$ is a local complete intersection, then so is $Y_1$. -/
@[paper Lan26l "cor:lci_visitor"]
theorem isLocalCompleteIntersection_of_fullyFaithful
    (Φ : BoundedCoherentDerived Y₁ ⥤ BoundedCoherentDerived Y₂) [Φ.CommShift ℤ]
    [Φ.IsTriangulated] [Φ.Full] [Φ.Faithful]
    (hΦ : letI := modulesLinearOverField k f₁
      letI := modulesLinearOverField k f₂
      Φ.Linear k)
    (h : haveI := LocallyOfFiniteType.isLocallyNoetherian f₂
      Y₂.IsLocalCompleteIntersection) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f₁
    Y₁.IsLocalCompleteIntersection := by
  have h₂ := ((isLocalCompleteIntersection_tfae k f₂).out 1 2).1 h
  exact ((isLocalCompleteIntersection_tfae k f₁).out 1 2).2 fun A hA ↦
    (hasPolynomialExtGrowth_boundedCoherentDerived_map_iff k f₁ f₂ Φ hΦ ⟨A, hA⟩).1
      (h₂ _ (Φ.obj ⟨A, hA⟩).property)

end DCAG.CompleteIntersection
