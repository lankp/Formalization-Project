/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.AdjunctionUnitTruncations
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-!
# Exact functors on complexes with acyclic cohomology

Let `G : D(𝒜) ⥤ D(ℬ)` be an exact functor that is left exact for the canonical t-structures, and
let `K` be an object of `D(𝒜)` whose cohomology objects are acyclic for `G`: the object
`G(H^j(K)[-j])` has cohomology only in degree `j`. Then `H^i(G(K)) ≅ H^i(G(H^i(K)[-i]))`. This is
the degenerate case of the spectral sequence `H^p(G(H^q(K))) ⇒ H^{p + q}(G(K))`. If `G` has bounded
cohomological dimension, acyclicity is needed only for the `H^j(K)` with `j` not too small.

## Main results

* `CategoryTheory.Functor.isLE_obj_of_acyclic_homology`: if the cohomology of `K` vanishes
  above `n` and is acyclic for `G` in the degrees `≥ n₀`, and `G` maps the objects in degrees `< n₀`
  with cohomology of the same kind into degrees `≤ m`, then the cohomology of `G(K)` vanishes above
  `max m n`.
* `CategoryTheory.Functor.nonempty_homology_obj_iso_of_acyclic_homology`:
  `H^i(G(K)) ≅ H^i(G(H^i(K)[-i]))`.

## References

* [Stacks Project, Tag 015J](https://stacks.math.columbia.edu/tag/015J)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Stacks.DerivedCategory.AdjunctionUnitTruncations
  (isIso_homologyMap_mor₁_of_isZero isIso_homologyMap_mor₂_of_isZero)

namespace DerivedCategory

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- An object with cohomology only in degree `n` is its cohomology object placed in degree `n`. -/
theorem nonempty_iso_singleFunctor_homology (K : DerivedCategory A) (n : ℤ) [K.IsGE n] [K.IsLE n] :
    Nonempty (K ≅ (singleFunctor A n).obj ((homologyFunctor A n).obj K)) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE K n
  exact ⟨e ≪≫ (singleFunctor A n).mapIso
    (((singleFunctorCompHomologyFunctorIso A n).app M).symm ≪≫
      (homologyFunctor A n).mapIso e.symm)⟩

/-- A property of objects of `𝒜` that holds for zero and for the cohomology of `K` in the degrees
`< n` holds for the cohomology of `τ_{< n} K`. -/
theorem prop_homology_truncLT_obj {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms]
    (hP : ∀ Z : A, IsZero Z → P Z) (K : DerivedCategory A) (n : ℤ)
    (hK : ∀ j < n, P ((homologyFunctor A j).obj K)) (j : ℤ) :
    P ((homologyFunctor A j).obj ((TStructure.t.truncLT n).obj K)) := by
  rcases lt_or_ge j n with hj | hj
  · exact P.prop_of_iso ((truncLTCompHomologyFunctorIso n j hj).app K).symm (hK j hj)
  · exact hP _ (isZero_of_isLE ((TStructure.t.truncLT n).obj K) (n - 1) j (by lia))

end DerivedCategory

open DerivedCategory

namespace CategoryTheory.Functor

variable {A B : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
  [Category B] [Abelian B] [HasDerivedCategory B]
  (G : DerivedCategory A ⥤ DerivedCategory B) [G.CommShift ℤ] [G.IsTriangulated]
  {P : ObjectProperty A} [P.IsClosedUnderIsomorphisms] (hP : ∀ Z : A, IsZero Z → P Z) {n₀ m : ℤ}
  (hlow : ∀ L : DerivedCategory A, (∀ j, P ((homologyFunctor A j).obj L)) → L.IsLE (n₀ - 1) →
    (G.obj L).IsLE m)

include hP hlow

/-- Let `P` be a property of the objects of `𝒜` such that `G` maps the objects with cohomology in
`P` and in degrees `< n₀` into degrees `≤ m`. If the cohomology of `K` is in `P`, vanishes in the
degrees `≥ n₀ + k` and is acyclic for `G` in the degrees `≥ n₀`, then the cohomology of `G(K)`
vanishes above `max m (n₀ + k - 1)`. -/
theorem isLE_obj_of_acyclic_homology (k : ℕ) (K : DerivedCategory A)
    (hK : ∀ j, P ((homologyFunctor A j).obj K)) (hKle : K.IsLE (n₀ + k - 1))
    (hac : ∀ j, n₀ ≤ j → j < n₀ + k →
      (G.obj ((singleFunctor A j).obj ((homologyFunctor A j).obj K))).IsLE j) :
    (G.obj K).IsLE (max m (n₀ + k - 1)) := by
  induction k generalizing K with
  | zero =>
    have := hlow K hK (by simpa using hKle)
    exact TStructure.t.isLE_of_le _ m _ (le_max_left _ _)
  | succ k ih =>
    obtain ⟨n, hn⟩ : ∃ n : ℤ, n = n₀ + k := ⟨_, rfl⟩
    have hs : n₀ + ((k + 1 : ℕ) : ℤ) - 1 = n := by push_cast; lia
    rw [hs] at hKle ⊢
    let T := (TStructure.t.triangleLTGE n).obj K
    have hT : T ∈ distTriang _ := TStructure.t.triangleLTGE_distinguished n K
    have h₁ : (G.obj T.obj₁).IsLE (max m (n - 1)) := by
      rw [hn]
      refine ih T.obj₁ (prop_homology_truncLT_obj hP K n fun j _ ↦ hK j)
        (hn ▸ (inferInstance : ((TStructure.t.truncLT n).obj K).IsLE (n - 1))) fun j hj hj' ↦ ?_
      have := hac j hj (by push_cast; lia)
      exact TStructure.t.isLE_of_iso (G.mapIso ((singleFunctor A j).mapIso
        ((truncLTCompHomologyFunctorIso n j (by lia)).app K))).symm j
    have h₃ : (G.obj T.obj₃).IsLE n := by
      have : T.obj₃.IsGE n := inferInstanceAs (((TStructure.t.truncGE n).obj K).IsGE n)
      have : T.obj₃.IsLE n := inferInstanceAs (((TStructure.t.truncGE n).obj K).IsLE n)
      obtain ⟨e⟩ := nonempty_iso_singleFunctor_homology T.obj₃ n
      have := hac n (by lia) (by push_cast; lia)
      exact TStructure.t.isLE_of_iso (G.mapIso (e ≪≫ (singleFunctor A n).mapIso
        ((truncGECompHomologyFunctorIso n n le_rfl).app K).symm)).symm n
    have h₁' := TStructure.t.isLE_of_le (G.obj T.obj₁) (max m (n - 1)) (max m n)
      (max_le_max le_rfl (by lia))
    have h₃' := TStructure.t.isLE_of_le (G.obj T.obj₃) n (max m n) (le_max_right _ _)
    exact TStructure.t.isLE₂ _ (G.map_distinguished T hT) _ h₁' h₃'

/-- If the cohomology of `K` in the degrees $n_0\le j<n_0+k$ is acyclic for `G`, then `G` maps
$\tau_{<n_0+k}K$ into degrees $\le n_0+k-1$. -/
private theorem isLE_obj_truncLT (K : DerivedCategory A)
    (hK : ∀ j, P ((homologyFunctor A j).obj K)) (k : ℕ) (hmk : m < n₀ + k)
    (hac : ∀ j, n₀ ≤ j → j < n₀ + k →
      (G.obj ((singleFunctor A j).obj ((homologyFunctor A j).obj K))).IsLE j) :
    (G.obj ((TStructure.t.truncLT (n₀ + k)).obj K)).IsLE (n₀ + k - 1) := by
  have h := G.isLE_obj_of_acyclic_homology hP hlow k ((TStructure.t.truncLT (n₀ + k)).obj K)
    (prop_homology_truncLT_obj hP K (n₀ + k) fun j _ ↦ hK j)
    (inferInstanceAs (((TStructure.t.truncLT (n₀ + k)).obj K).IsLE (n₀ + k - 1))) fun j hj hj' ↦ by
      have := hac j hj hj'
      exact TStructure.t.isLE_of_iso (G.mapIso ((singleFunctor A j).mapIso
        ((truncLTCompHomologyFunctorIso (n₀ + k) j hj').app K))).symm j
  rwa [max_eq_right (by lia)] at h

/-- Let `P` be a property of the objects of `𝒜` that holds for zero objects, such that `G` maps the
objects with cohomology in `P` and in degrees `< n₀` into degrees `≤ m`, and assume that `G` is left
exact. If the cohomology of `K` is in `P` and is acyclic for `G` in the degrees `n₀ ≤ j < i`, and
`n₀ ≤ i` and `m < i`, then `H^i(G(K)) ≅ H^i(G(H^i(K)[-i]))`. -/
theorem nonempty_homology_obj_iso_of_acyclic_homology
    (hG : ∀ (L : DerivedCategory A) (n : ℤ), L.IsGE n → (G.obj L).IsGE n) (K : DerivedCategory A)
    (hK : ∀ j, P ((homologyFunctor A j).obj K)) {i : ℤ} (hi : n₀ ≤ i) (hmi : m < i)
    (hac : ∀ j, n₀ ≤ j → j < i →
      (G.obj ((singleFunctor A j).obj ((homologyFunctor A j).obj K))).IsLE j) :
    Nonempty ((homologyFunctor B i).obj (G.obj K) ≅
      (homologyFunctor B i).obj
        (G.obj ((singleFunctor A i).obj ((homologyFunctor A i).obj K)))) := by
  obtain ⟨k, rfl⟩ := Int.le.dest hi
  set i : ℤ := n₀ + k
  let T := (TStructure.t.triangleLTGE i).obj K
  have hT : T ∈ distTriang _ := TStructure.t.triangleLTGE_distinguished i K
  have h₁ : (G.obj T.obj₁).IsLE (i - 1) := G.isLE_obj_truncLT hP hlow K hK k hmi hac
  have e₁ : IsIso ((homologyFunctor B i).map (G.map T.mor₂)) :=
    isIso_homologyMap_mor₂_of_isZero _ (G.map_distinguished T hT) i
      (isZero_of_isLE (G.obj T.obj₁) (i - 1) i (by lia))
      (isZero_of_isLE (G.obj T.obj₁) (i - 1) (i + 1) (by lia))
  let U := (TStructure.t.triangleLTGE (i + 1)).obj T.obj₃
  have hU : U ∈ distTriang _ := TStructure.t.triangleLTGE_distinguished (i + 1) T.obj₃
  have h₃ : (G.obj U.obj₃).IsGE (i + 1) :=
    hG _ _ (inferInstanceAs (((TStructure.t.truncGE (i + 1)).obj T.obj₃).IsGE (i + 1)))
  have e₂ : IsIso ((homologyFunctor B i).map (G.map U.mor₁)) :=
    isIso_homologyMap_mor₁_of_isZero _ (G.map_distinguished U hU) i
      (isZero_of_isGE (G.obj U.obj₃) (i + 1) (i - 1) (by lia))
      (isZero_of_isGE (G.obj U.obj₃) (i + 1) i (by lia))
  have : U.obj₁.IsLE i := by
    have h : ((TStructure.t.truncLT (i + 1)).obj T.obj₃).IsLE (i + 1 - 1) := inferInstance
    rwa [add_sub_cancel_right] at h
  have : T.obj₃.IsGE i := inferInstanceAs (((TStructure.t.truncGE i).obj K).IsGE i)
  have : U.obj₁.IsGE i :=
    inferInstanceAs (((TStructure.t.truncLT (i + 1)).obj T.obj₃).IsGE i)
  obtain ⟨e⟩ := nonempty_iso_singleFunctor_homology U.obj₁ i
  let e₃ : (homologyFunctor A i).obj U.obj₁ ≅ (homologyFunctor A i).obj K :=
    (truncLTCompHomologyFunctorIso (i + 1) i (by lia)).app T.obj₃ ≪≫
      ((truncGECompHomologyFunctorIso i i le_rfl).app K).symm
  exact ⟨@asIso _ _ _ _ _ e₁ ≪≫ (@asIso _ _ _ _ _ e₂).symm ≪≫
    (homologyFunctor B i).mapIso (G.mapIso (e ≪≫ (singleFunctor A i).mapIso e₃))⟩

end CategoryTheory.Functor
