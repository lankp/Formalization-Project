/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import StacksFrontier.Algebra.Homology.DerivedCategory.TriangleMorphismHomology
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncationLevelHomology

/-!
# Correcting a truncation in its lowest degree

Let `P` be an object of a derived category and `G ⟶ τ^{≥ m} P` a morphism from an object in degrees
at most `m`, with cone `Q`.  The composite `P ⟶ τ^{≥ m} P ⟶ Q` has its cone in degrees at most
`m - 1`.  After an exact functor it is an isomorphism, provided that the images have cohomology in
the right degrees.

## Main results

* `DerivedCategory.isLE_obj₃_of_isIso_homologyMap`: the cone of a morphism that is an isomorphism on
  the top cohomology.
* `DerivedCategory.isIso_comp_of_isIso_homologyMap`: when the composite `P ⟶ W ⟶ Q` is an
  isomorphism.
* `DerivedCategory.isLE_cone_truncGEπ_comp`: the cone of `P ⟶ τ^{≥ m} P ⟶ Q`.

## Tags

derived category, truncation, octahedral axiom
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- The third object of a distinguished triangle whose first morphism is an isomorphism on
cohomology in degree `n`, the source being in degrees at most `n` and the target in degree `n`,
lies in degrees at most `n - 2`. -/
theorem isLE_obj₃_of_isIso_homologyMap {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _)
    (n : ℤ) [T.obj₁.IsLE n] [T.obj₂.IsLE n] [T.obj₂.IsGE n]
    (hi : IsIso ((homologyFunctor C n).map T.mor₁)) : T.obj₃.IsLE (n - 2) := by
  rw [isLE_iff]
  intro i hni
  have h1 : (homologyFunctor C i).map T.mor₂ = 0 := by
    rw [← HomologySequence.epi_homologyMap_mor₁_iff _ hT]
    obtain hi' | rfl | hi' := lt_trichotomy i n
    · exact ⟨fun _ _ _ ↦ (T.obj₂.isZero_of_isGE n i hi').eq_of_src _ _⟩
    · infer_instance
    · exact ⟨fun _ _ _ ↦ (T.obj₂.isZero_of_isLE n i hi').eq_of_src _ _⟩
  have h2 : HomologySequence.δ T i (i + 1) rfl = 0 := by
    rw [← HomologySequence.mono_homologyMap_mor₁_iff _ hT i (i + 1) rfl]
    obtain hi' | hi' := (show n ≤ i + 1 by lia).eq_or_lt
    · subst hi'; infer_instance
    · exact ⟨fun _ _ _ ↦ (T.obj₁.isZero_of_isLE n (i + 1) hi').eq_of_tgt _ _⟩
  exact (HomologySequence.exact₃ T hT i (i + 1) rfl).isZero_of_both_zeros h1 h2

/-- The third object of a distinguished triangle has no cohomology in degree `i` if the second has
none in degree `i` and the first has none in degree `i + 1`. -/
theorem isZero_homologyFunctor_obj₃_of_isZero {T : Triangle (DerivedCategory C)}
    (hT : T ∈ distTriang _) (i : ℤ) (h₂ : IsZero ((homologyFunctor C i).obj T.obj₂))
    (h₁ : IsZero ((homologyFunctor C (i + 1)).obj T.obj₁)) :
    IsZero ((homologyFunctor C i).obj T.obj₃) :=
  isZero_homologyFunctor_obj₃ hT i ⟨fun _ _ _ ↦ h₂.eq_of_src _ _⟩ ⟨fun _ _ _ ↦ h₁.eq_of_tgt _ _⟩

/-- Let `L ⟶ P ⟶ W` and `G ⟶ W ⟶ Q` be distinguished, `L` without cohomology in degrees above
`m + 1`, `P` without cohomology in degrees up to `m + 1`, `W` in degrees at least `m`, and `G` with
cohomology in degree `m` only, where `G ⟶ W` is an isomorphism on it.  Then `P ⟶ W ⟶ Q` is an
isomorphism. -/
theorem isIso_comp_of_isIso_homologyMap {L P W G Q : DerivedCategory C} {l : L ⟶ P} {a : P ⟶ W}
    {w : W ⟶ L⟦(1 : ℤ)⟧} {γ : G ⟶ W} {b : W ⟶ Q} {e : Q ⟶ G⟦(1 : ℤ)⟧}
    (h₁ : Triangle.mk l a w ∈ distTriang _) (h₂ : Triangle.mk γ b e ∈ distTriang _) (m : ℤ)
    (hL : ∀ i, m + 1 < i → IsZero ((homologyFunctor C i).obj L))
    (hP : ∀ i ≤ m + 1, IsZero ((homologyFunctor C i).obj P)) (hW : W.IsGE m)
    (hG : ∀ i ≠ m, IsZero ((homologyFunctor C i).obj G))
    (hγ : IsIso ((homologyFunctor C m).map γ)) : IsIso (a ≫ b) := by
  have hW' : IsZero ((homologyFunctor C (m + 1)).obj W) :=
    isZero_homologyFunctor_obj₃_of_isZero h₁ (m + 1) (hP _ le_rfl) (hL _ (by lia))
  have hQ (i : ℤ) (hi : i ≤ m + 1) : IsZero ((homologyFunctor C i).obj Q) := by
    obtain rfl | hi := hi.eq_or_lt
    · exact isZero_homologyFunctor_obj₃_of_isZero h₂ (m + 1) hW' (hG _ (by lia))
    obtain rfl | hi := (show i ≤ m by lia).eq_or_lt
    · exact isZero_homologyFunctor_obj₃ h₂ i (inferInstanceAs
        (Epi ((homologyFunctor C i).map γ)))
        ⟨fun _ _ _ ↦ (hG (i + 1) (by lia)).eq_of_tgt _ _⟩
    · refine isZero_homologyFunctor_obj₃ h₂ i
        ⟨fun _ _ _ ↦ (isZero_of_isGE W m i hi).eq_of_src _ _⟩ ?_
      obtain rfl | hi := (show i + 1 ≤ m by lia).eq_or_lt
      · exact inferInstanceAs (Mono ((homologyFunctor C (i + 1)).map γ))
      · exact ⟨fun _ _ _ ↦ (hG (i + 1) (by lia)).eq_of_tgt _ _⟩
  rw [DerivedCategory.isIso_iff]
  intro i
  obtain hi | hi := le_or_gt i (m + 1)
  · exact ⟨0, (hP i hi).eq_of_src _ _, (hQ i hi).eq_of_src _ _⟩
  · rw [Functor.map_comp]
    exact IsIso.comp_isIso'
      (Stacks.TruncationLevel.isIso_homologyMap_mor₂ _ h₁ i (hL i hi) (hL _ (by lia)))
      (Stacks.TruncationLevel.isIso_homologyMap_mor₂ _ h₂ i (hG i (by lia)) (hG _ (by lia)))

/-- Let `G ⟶ τ^{≥ m} P ⟶ Q` be distinguished with `G` in degrees at most `m`.  Then the cone of the
composite `P ⟶ τ^{≥ m} P ⟶ Q` lies in degrees at most `n`, for every `n ≥ m - 1`. -/
theorem isLE_cone_truncGEπ_comp {P G Q K : DerivedCategory C} (m n : ℤ) (hmn : m - 1 ≤ n)
    {γ : G ⟶ (TStructure.t.truncGE m).obj P} {b : (TStructure.t.truncGE m).obj P ⟶ Q}
    {e : Q ⟶ G⟦(1 : ℤ)⟧} (hb : Triangle.mk γ b e ∈ distTriang _) [G.IsLE m]
    {p : Q ⟶ K} {d : K ⟶ P⟦(1 : ℤ)⟧}
    (hK : Triangle.mk ((TStructure.t.truncGEπ m).app P ≫ b) p d ∈ distTriang _) :
    K.IsLE n := by
  have o := Triangulated.someOctahedron rfl
    (rot_of_distTriang _ (TStructure.t.triangleLTGE_distinguished m P))
    (rot_of_distTriang _ hb) hK
  have h1 : TStructure.t.IsLE (((TStructure.t.truncLT m).obj P)⟦(1 : ℤ)⟧) (m - 1) := by
    have := TStructure.t.isLE_truncLT_obj P m (m - 1) (by lia)
    have := TStructure.t.isLE_shift ((TStructure.t.truncLT m).obj P) (m - 1) 1 (m - 2) (by lia)
    exact TStructure.t.isLE_of_le _ (m - 2) (m - 1) (by lia)
  have h2 : TStructure.t.IsLE K (m - 1) :=
    TStructure.t.isLE₂ _ o.mem (m - 1) h1 (TStructure.t.isLE_shift G m 1 (m - 1) (by lia))
  exact TStructure.t.isLE_of_le K (m - 1) n hmn

end DerivedCategory
