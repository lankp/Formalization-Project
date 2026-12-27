/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.HomAcyclic

/-!
# Cohomology of the cone of a morphism between separated degrees

Let `X ⟶ Y ⟶ Z ⟶ X[1]` be a triangle of a derived category with `X` in degrees `≥ n + 2` and `Y` in
degrees `≤ n`.  Then `Hᵏ(Y) ≅ Hᵏ(Z)` for `k ≤ n` and `Hᵏ(Z) ≅ Hᵏ⁺¹(X)` for `k > n`.

## Main results

* `DerivedCategory.isIso_homologyFunctor_map_mor₂`, `DerivedCategory.isIso_homologySequenceδ`: the
  two isomorphisms.
* `DerivedCategory.prop_homologyFunctor_obj₃`: a property of objects holds for the cohomology of `Z`
  if it holds for those of `X` and `Y`.
* `DerivedCategory.mono_homologyFunctor_map_hom₃`: a morphism of such triangles which is injective
  on the cohomology of `X` and `Y` is injective on that of `Z`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {T T' : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _) {n : ℤ}

include hT

/-- If the first object of a distinguished triangle is in degrees `≥ n + 2`, the second map is an
isomorphism on `Hᵏ` for `k ≤ n`. -/
theorem isIso_homologyFunctor_map_mor₂ [T.obj₁.IsGE (n + 2)] {k : ℤ} (hk : k ≤ n) :
    IsIso ((homologyFunctor C k).map T.mor₂) :=
  isIso_homologyMap_mor₂ hT k (T.obj₁.isZero_of_isGE (n + 2) _ (by lia))
    (T.obj₁.isZero_of_isGE (n + 2) _ (by lia))

/-- If the second object of a distinguished triangle is in degrees `≤ n`, the connecting map from
`Hᵏ` of the third object to `Hᵏ⁺¹` of the first is an isomorphism for `k > n`. -/
theorem isIso_homologySequenceδ [T.obj₂.IsLE n] {k : ℤ} (hk : n < k) :
    IsIso (HomologySequence.δ T k (k + 1)) := by
  have := (HomologySequence.exact₃ T hT k (k + 1) rfl).mono_g
    ((isZero_of_isLE T.obj₂ n k hk).eq_of_src _ _)
  have := (HomologySequence.exact₁ T hT k (k + 1) rfl).epi_f
    ((isZero_of_isLE T.obj₂ n (k + 1) (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The cohomology of the third object of a triangle whose first object is in degrees `≥ n + 2` and
whose second object is in degrees `≤ n` is that of the other two. -/
theorem prop_homologyFunctor_obj₃ [T.obj₁.IsGE (n + 2)] [T.obj₂.IsLE n] (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] (h₁ : ∀ k, P ((homologyFunctor C k).obj T.obj₁))
    (h₂ : ∀ k, P ((homologyFunctor C k).obj T.obj₂)) (k : ℤ) :
    P ((homologyFunctor C k).obj T.obj₃) := by
  rcases le_or_gt k n with hk | hk
  · have := isIso_homologyFunctor_map_mor₂ hT hk
    exact P.prop_of_iso (asIso ((homologyFunctor C k).map T.mor₂)) (h₂ k)
  · have := isIso_homologySequenceδ hT hk
    exact P.prop_of_iso (asIso (HomologySequence.δ T k (k + 1) rfl)).symm (h₁ (k + 1))

/-- Let $X\to Y\to Z\to X[1]$ be a distinguished triangle with `X` in degrees $\ge n+2$ and `Y` in
degrees $\ge a$, where $a\le n+1$. Then `Z` is in degrees $\ge a$. -/
theorem isGE_obj₃ {a : ℤ} (ha : a ≤ n + 1) [T.obj₁.IsGE (n + 2)] [T.obj₂.IsGE a] :
    T.obj₃.IsGE a := by
  rw [isGE_iff]
  intro k hk
  have := isIso_homologyFunctor_map_mor₂ hT (n := n) (k := k) (by lia)
  exact (isZero_of_isGE T.obj₂ a k hk).of_iso (asIso ((homologyFunctor C k).map T.mor₂)).symm

/-- Let $X\to Y\to Z\to X[1]$ be a distinguished triangle with `X` in degrees $\le n+2$ and `Y` in
degrees $\le n$. Then `Z` is in degrees $\le n+1$. -/
theorem isLE_obj₃ [T.obj₁.IsLE (n + 2)] [T.obj₂.IsLE n] : T.obj₃.IsLE (n + 1) := by
  rw [isLE_iff]
  intro k hk
  have := isIso_homologySequenceδ hT (n := n) (k := k) (by lia)
  exact (isZero_of_isLE T.obj₁ (n + 2) (k + 1) (by lia)).of_iso
    (asIso (HomologySequence.δ T k (k + 1) rfl))

include hT' in
/-- A morphism of triangles whose first objects are in degrees `≥ n + 2` and whose second objects
are in degrees `≤ n` is injective on the cohomology of the third objects if it is so on that of the
other two. -/
theorem mono_homologyFunctor_map_hom₃ [T.obj₁.IsGE (n + 2)] [T.obj₂.IsLE n]
    [T'.obj₁.IsGE (n + 2)] [T'.obj₂.IsLE n] (φ : T ⟶ T')
    (h₁ : ∀ k, Mono ((homologyFunctor C k).map φ.hom₁))
    (h₂ : ∀ k, Mono ((homologyFunctor C k).map φ.hom₂)) (k : ℤ) :
    Mono ((homologyFunctor C k).map φ.hom₃) := by
  rcases le_or_gt k n with hk | hk
  · have := isIso_homologyFunctor_map_mor₂ hT hk
    have := isIso_homologyFunctor_map_mor₂ hT' hk
    have h := congrArg (homologyFunctor C k).map φ.comm₂
    rw [Functor.map_comp, Functor.map_comp, ← IsIso.eq_inv_comp] at h
    rw [h]
    infer_instance
  · have := isIso_homologySequenceδ hT hk
    have := isIso_homologySequenceδ hT' hk
    have h : (homologyFunctor C k).map φ.hom₃ ≫ HomologySequence.δ T' k (k + 1) =
        HomologySequence.δ T k (k + 1) ≫ (homologyFunctor C (k + 1)).map φ.hom₁ :=
      (homologyFunctor C 0).homologySequenceδ_naturality φ k (k + 1) rfl
    rw [← IsIso.eq_comp_inv] at h
    rw [h]
    infer_instance

end DerivedCategory
