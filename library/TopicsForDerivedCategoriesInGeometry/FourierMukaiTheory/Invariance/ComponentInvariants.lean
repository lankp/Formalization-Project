/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.ConnectedComponents
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.KrullDimension

/-!
# Invariants of the connected components of Fourier–Mukai partners

The connected components of two Fourier–Mukai partners that are proper over a field are matched so
that matched components are Fourier–Mukai partners, for the restriction of the kernel, and have the
same Krull dimension and the same depths at closed points.

## Main results

* `DCAG.Invariance.exists_equiv_connectedComponents_of_isEquivalenceOn`: [Lan26k,
  Proposition 6.12].

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Proposition 6.12.

## Tags

algebraic space, connected component, depth, Krull dimension, Fourier–Mukai partner
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.IntegralTransform

universe u

namespace DCAG.Invariance

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {Y₁ Y₂ : AlgebraicSpaces B S hS}
  {f₁ : Y₁ ⟶ AlgebraicSpace.fieldSpace hS hk σ} {f₂ : Y₂ ⟶ AlgebraicSpace.fieldSpace hS hk σ}

/-- **Proposition 6.12** (`prop:connected_components`): the connected components of Fourier–Mukai
partners.

Source statement: "Let $f_i\colon Y_i\to\operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field. Assume that $Y_1$ and $Y_2$ are Fourier–Mukai partners given by $E\in
D^b_{\operatorname{coh}}(Y_1\times_kY_2)$. Then there exists a bijection between the connected
components of $|Y_1|$ and those of $|Y_2|$ with the following property: If $j_C\colon C\to Y_1$ and
$j_D\colon D\to Y_2$ are the open immersions of the open subspaces corresponding to matched
connected components, then $C$ and $D$ are proper over $k$, they are Fourier–Mukai partners given by
$\mathbf{L}(j_C\times_k j_D)^\ast E$, and $\dim C=\dim D$,
$\{\operatorname{depth}_c(C):c\in|C|\textrm{ closed}\} =\{\operatorname{depth}_d(D):d\in|D|\textrm{
closed}\}$."

A connected component is given by any open immersion whose image it is. -/
@[paper Lan26k "prop:connected_components"]
theorem exists_equiv_connectedComponents_of_isEquivalenceOn (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (h : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) :
    ∃ e : ConnectedComponents (Pts Y₁) ≃ ConnectedComponents (Pts Y₂),
      ∀ (c : ConnectedComponents (Pts Y₁)) {C D' : AlgebraicSpaces B S hS} (j₁ : C ⟶ Y₁)
        (j₂ : D' ⟶ Y₂), IsOpenImmersion B S hS j₁.hom → IsOpenImmersion B S hS j₂.hom →
        Set.range (ptsMap j₁) = ConnectedComponents.mk ⁻¹' {c} →
        Set.range (ptsMap j₂) = ConnectedComponents.mk ⁻¹' {e c} →
          IsProperHom (j₁ ≫ f₁) ∧ IsProperHom (j₂ ≫ f₂) ∧
          DbCoh _ ((pull (prodMap f₁ f₂ j₁ j₂)).obj E) ∧
          IsEquivalenceOn (DbCoh C) (DbCoh D')
            (transformOver (j₁ ≫ f₁) (j₂ ≫ f₂) ((pull (prodMap f₁ f₂ j₁ j₂)).obj E)) ∧
          dimension B S hS C.1 C.2 = dimension B S hS D'.1 D'.2 ∧
          {d | ∃ x : Pts C, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x = d} =
            {d | ∃ x : Pts D', IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth B S hS x =
              d} := by
  obtain ⟨e, he⟩ := exists_equiv_connectedComponents_isEquivalenceOn hf₁ hf₂ hE h
  refine ⟨e, fun c C D' j₁ j₂ hj₁ hj₂ hr₁ hr₂ ↦ ?_⟩
  obtain ⟨hp₁, hp₂, hE', h'⟩ := he c j₁ j₂ hj₁ hj₂ hr₁ hr₂
  exact ⟨hp₁, hp₂, hE', h', dimension_eq_of_isEquivalenceOn hp₁ hp₂ hE' h',
    setOf_localRingDepth_eq_of_isEquivalenceOn hp₁ hp₂ hE' h'⟩

end DCAG.Invariance
