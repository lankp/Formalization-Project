/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.ConnectedComponents.Indecomposable
public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.OrthogonalDecomposition.Basic
import FourierMukai.AlgebraicSpace.OpenSubspace
import FourierMukai.CategoricalPreliminaries.EquivalenceOn

/-!
# Derived equivalences and connected components

An exact equivalence $D^b_{\mathrm{coh}}(X_1) \to D^b_{\mathrm{coh}}(X_2)$, for Noetherian algebraic
spaces $X_1$ and $X_2$, matches the connected components of $|X_1|$ with those of $|X_2|$.

## Main results

* `FourierMukai.AlgebraicSpace.existsUnique_equiv_connectedComponents`: [Lan26k, Corollary 6.11].

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Corollary 6.11.

## Tags

algebraic space, connected component, derived equivalence, orthogonal decomposition
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

open FourierMukai.CategoricalPreliminaries FourierMukai.Equivalence

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The full subcategory of $D^b_{\mathrm{coh}}(X)$ of a connected component of $|X|$ is
indecomposable: it is equivalent to $D^b_{\mathrm{coh}}$ of the component. -/
theorem isIndecomposable_componentSubcategory {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) (c : ConnectedComponents (Pts X)) :
    IsIndecomposable (componentSubcategory hX c).FullSubcategory := by
  have hj : IsOpenImmersion B S hS (componentι hX c).hom :=
    Openness.isOpenImmersion_openPointsSubspaceHom _
    _
  have hc := isClosed_range_componentι hX c
  obtain ⟨h₁, h₂, h₃⟩ := pushDbCoh_full_faithful_isTriangulated _ hj hc
  exact (ObjectProperty.isIndecomposable_iff_of_eq_essImage (pushDbCoh _ hj hc) rfl).2
    (isIndecomposable_dbCoh (isNoetherianSpace_of_isOpenImmersion_of_isClosed_range _ hX hj hc)
      (connectedSpace_pts_of_range_ptsMap_eq hj (Openness.range_ptsMap_openPointsSubspaceHom _ _)))

/-- **Corollary 6.11** (`cor:components_categorical`): an exact equivalence of the categories
$D^b_{\mathrm{coh}}$ matches the connected components.

Source statement: "Let $X_1$ and $X_2$ be Noetherian algebraic spaces and let
$F\colon D^b_{\operatorname{coh}}(X_1)\to D^b_{\operatorname{coh}}(X_2)$ be an exact equivalence.
Then there exists a unique bijection between the connected components of $|X_1|$ and those of
$|X_2|$ such that, for matched components $X_1^\prime$ and $X_2^\prime$, the equivalence $F$
restricts, under the identifications of Lemma 6.9 (3), to an equivalence
$D^b_{\operatorname{coh}}(X_1^\prime)\to D^b_{\operatorname{coh}}(X_2^\prime)$."

The category $D^b_{\mathrm{coh}}(X_i')$ is identified with `componentSubcategory`, the essential
image of its direct image functor. -/
@[paper Lan26k "cor:components_categorical"]
theorem existsUnique_equiv_connectedComponents {X₁ X₂ : AlgebraicSpaces B S hS}
    (hX₁ : IsNoetherianSpace X₁) (hX₂ : IsNoetherianSpace X₂)
    (F : (DbCoh X₁).FullSubcategory ⥤ (DbCoh X₂).FullSubcategory) [F.CommShift ℤ]
    [F.IsTriangulated] [F.IsEquivalence] :
    ∃! e : ConnectedComponents (Pts X₁) ≃ ConnectedComponents (Pts X₂),
      ∀ c, IsEquivalenceOn (componentSubcategory hX₁ c) (componentSubcategory hX₂ (e c)) F := by
  have := (finite_and_isClopen_connectedComponent hX₁).1
  have := (finite_and_isClopen_connectedComponent hX₂).1
  have h₁ := isOrthogonalDecomposition_componentSubcategory hX₁
  have h₂ := isOrthogonalDecomposition_componentSubcategory hX₂
  have hi₁ (c) : IsIndecomposable ((componentSubcategory hX₁ c).map F).FullSubcategory :=
    (ObjectProperty.isIndecomposable_map_iff _ F).2 (isIndecomposable_componentSubcategory hX₁ c)
  have hi₂ := isIndecomposable_componentSubcategory hX₂
  simpa only [isEquivalenceOn_iff_map_eq] using (h₁.map F).existsUnique_equiv h₂

/-- **The bijection between the connected components given by an exact equivalence**, for any open
immersions `j₁ c` and `j₂ c` whose images are the connected components of $|X_1|$ and $|X_2|$. -/
theorem existsUnique_equiv_of_isOpenImmersion {X₁ X₂ : AlgebraicSpaces B S hS}
    (hX₁ : IsNoetherianSpace X₁) (hX₂ : IsNoetherianSpace X₂)
    {C₁ : ConnectedComponents (Pts X₁) → AlgebraicSpaces B S hS} (j₁ : ∀ c, C₁ c ⟶ X₁)
    (hj₁ : ∀ c, IsOpenImmersion B S hS (j₁ c).hom)
    (hr₁ : ∀ c, Set.range (ptsMap (j₁ c)) = ConnectedComponents.mk ⁻¹' {c})
    {C₂ : ConnectedComponents (Pts X₂) → AlgebraicSpaces B S hS} (j₂ : ∀ c, C₂ c ⟶ X₂)
    (hj₂ : ∀ c, IsOpenImmersion B S hS (j₂ c).hom)
    (hr₂ : ∀ c, Set.range (ptsMap (j₂ c)) = ConnectedComponents.mk ⁻¹' {c})
    (F : (DbCoh X₁).FullSubcategory ⥤ (DbCoh X₂).FullSubcategory) [F.CommShift ℤ]
    [F.IsTriangulated] [F.IsEquivalence] :
    ∃! e : ConnectedComponents (Pts X₁) ≃ ConnectedComponents (Pts X₂),
      ∀ c, IsEquivalenceOn
        (fun E ↦ ∃ A, DbCoh (C₁ c) A ∧ Nonempty (E.obj ≅ (push (j₁ c)).obj A))
        (fun E ↦ ∃ A, DbCoh (C₂ (e c)) A ∧ Nonempty (E.obj ≅ (push (j₂ (e c))).obj A)) F := by
  simpa only [componentSubcategory_eq_of_isOpenImmersion hX₁ (hj₁ _) (hr₁ _),
    componentSubcategory_eq_of_isOpenImmersion hX₂ (hj₂ _) (hr₂ _)] using
    existsUnique_equiv_connectedComponents hX₁ hX₂ F

end FourierMukai.AlgebraicSpace
