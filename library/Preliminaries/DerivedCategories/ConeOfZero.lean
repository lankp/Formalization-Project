/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/ConeOfZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.Elementary

/-!
# The cone of a zero morphism

## Main results

* `CategoryTheory.Pretriangulated.exists_isIso_biprod_desc_of_mor₁_eq_zero`,
  `CategoryTheory.Pretriangulated.nonempty_iso_biprod_shift_of_mor₁_eq_zero`: if the first morphism
  of a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` is zero, then `Z ≅ Y ⊞ X⟦1⟧`.
* `CategoryTheory.Pretriangulated.nonempty_iso_biprod_shift_of_cone_biprod_map_id_zero`: the cone of
  `𝟙 ⊕ 0 : A ⊞ B ⟶ A ⊞ B` is `B ⊞ B⟦1⟧`.

## References

* [Stacks Project, Tag 05QT](https://stacks.math.columbia.edu/tag/05QT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasBinaryBiproducts C]

/-- Let `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` be a distinguished triangle whose first morphism is zero. Then the third
has a right inverse `s : X⟦1⟧ ⟶ Z`, and `Y ⊞ X⟦1⟧ ⟶ Z` is an isomorphism. -/
theorem exists_isIso_biprod_desc_of_mor₁_eq_zero (T : Triangle C) (hT : T ∈ distTriang C)
    (hf : T.mor₁ = 0) :
    ∃ s : T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₃, s ≫ T.mor₃ = 𝟙 (T.obj₁⟦(1 : ℤ)⟧) ∧
      IsIso (biprod.desc T.mor₂ s : T.obj₂ ⊞ T.obj₁⟦(1 : ℤ)⟧ ⟶ T.obj₃) :=
  splits_of_mor₃_eq_zero T.rotate (rot_of_distTriang T hT)
    (by rw [Triangle.rotate_mor₃, hf, Functor.map_zero]; exact neg_zero)

/-- If the first morphism of a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` is zero, then
`Y ⊞ X⟦1⟧ ≅ Z`. -/
theorem nonempty_iso_biprod_shift_of_mor₁_eq_zero (T : Triangle C) (hT : T ∈ distTriang C)
    (hf : T.mor₁ = 0) :
    Nonempty (T.obj₂ ⊞ T.obj₁⟦(1 : ℤ)⟧ ≅ T.obj₃) :=
  let ⟨s, _, _⟩ := exists_isIso_biprod_desc_of_mor₁_eq_zero T hT hf
  ⟨asIso (biprod.desc T.mor₂ s)⟩

/-- The cone of `𝟙 ⊕ 0 : A ⊞ B ⟶ A ⊞ B` is isomorphic to `B ⊞ B⟦1⟧`. -/
theorem nonempty_iso_biprod_shift_of_cone_biprod_map_id_zero {A B Z : C} (g : A ⊞ B ⟶ Z)
    (h : Z ⟶ (A ⊞ B)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (biprod.map (𝟙 A) (0 : B ⟶ B)) g h ∈ distTriang C) :
    Nonempty (B ⊞ B⟦(1 : ℤ)⟧ ≅ Z) := by
  have h12 : biprod.map (𝟙 A) (0 : B ⟶ B) ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h31 : h ≫ (biprod.map (𝟙 A) (0 : B ⟶ B))⟦(1 : ℤ)⟧' = 0 :=
    comp_distTriang_mor_zero₃₁ _ hT
  have hinlg : (biprod.inl : A ⟶ A ⊞ B) ≫ g = 0 := by simpa using biprod.inl ≫= h12
  have hg : (biprod.snd : A ⊞ B ⟶ B) ≫ (biprod.inr ≫ g) = g := by ext <;> simp [hinlg]
  have hhfst : h ≫ (biprod.fst : A ⊞ B ⟶ A)⟦(1 : ℤ)⟧' = 0 := by
    simpa [← Functor.map_comp] using h31 =≫ (biprod.fst : A ⊞ B ⟶ A)⟦(1 : ℤ)⟧'
  have hh : (h ≫ (biprod.snd : A ⊞ B ⟶ B)⟦(1 : ℤ)⟧') ≫
      (biprod.inr : B ⟶ A ⊞ B)⟦(1 : ℤ)⟧' = h := by
    conv_rhs =>
      rw [← Category.comp_id h, ← CategoryTheory.Functor.map_id (shiftFunctor C (1 : ℤ)),
        ← biprod.total]
    rw [Functor.map_add, Functor.map_comp, Functor.map_comp, Preadditive.comp_add,
      ← Category.assoc, ← Category.assoc, hhfst, zero_comp, zero_add]
  let S : Triangle C := Triangle.mk (0 : B ⟶ B) (biprod.inr ≫ g)
    (h ≫ (biprod.snd : A ⊞ B ⟶ B)⟦(1 : ℤ)⟧')
  have hS : S ∈ distTriang C :=
    retract_distinguished hT
      { i := Triangle.homMk S _ biprod.inr biprod.inr (𝟙 Z) (by simp [S]) (by simp [S])
              (by simpa [S] using hh)
        r := Triangle.homMk _ S biprod.snd biprod.snd (𝟙 Z) (by simp [S])
              (by simpa [S] using hg.symm) (by simp [S])
        retract := by ext <;> simp [S] }
  exact nonempty_iso_biprod_shift_of_mor₁_eq_zero S hS rfl

end CategoryTheory.Pretriangulated

end
