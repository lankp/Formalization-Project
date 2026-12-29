/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/SequentialPostnikovComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Preliminaries.DerivedCategories.SequentialPostnikovSystems

/-!
# Comparing the images of two sequential Postnikov systems

Let `Φ : C₁ ⥤ D` and `Ψ : C₂ ⥤ D` be triangulated functors, and let `P` and `Q` be sequential
Postnikov systems in `C₁` and `C₂` for complexes `… ⟶ X₁ ⟶ X₀` and `… ⟶ X'₁ ⟶ X'₀`. If the
images `Φ Xₙ` and `Ψ X'ₙ` are isomorphic compatibly with the differentials, and every
`Hom(Φ Xᵢ[t], Ψ X'ⱼ)` with `t > 0` vanishes, then the two systems `n ↦ Φ(Yₙ)[n]` and
`n ↦ Ψ(Y'ₙ)[n]` over `ℕ` are isomorphic. This is the uniqueness half of [Stacks, Tag 0D83],
applied to the images of the two systems, and it is the step of the construction of
[Stacks, Section 0G07] that identifies the transform of the totalization of
`ℰᵢ ⊠ F(𝒢ᵢ)` with the image under `F` of the transform of the totalization of `ℰᵢ ⊠ 𝒢ᵢ`.

The second construction lifts a sequential Postnikov system all of whose objects lie in a
triangulated subcategory into that subcategory; it is what lets a functor defined only on the
subcategory, such as a functor on perfect complexes, be applied to it.

## Main definitions

* `CategoryTheory.Triangulated.SequentialPostnikovSystem.lift`: a sequential Postnikov system
  with all terms and objects in a triangulated subcategory, read in that subcategory.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C₁ : Type u₁} [Category.{v₁} C₁] [HasZeroObject C₁] [Preadditive C₁] [HasShift C₁ ℤ]
  [∀ t : ℤ, (shiftFunctor C₁ t).Additive] [Pretriangulated C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [HasZeroObject C₂] [Preadditive C₂] [HasShift C₂ ℤ]
  [∀ t : ℤ, (shiftFunctor C₂ t).Additive] [Pretriangulated C₂]
  {D : Type u₃} [Category.{v₃} D] [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ t : ℤ, (shiftFunctor D t).Additive] [Pretriangulated D]

/-- **A sequential Postnikov system whose terms and objects lie in a triangulated subcategory**
`S` is a sequential Postnikov system in `S`: a triangle of `S` is distinguished exactly when its
image in the ambient category is. -/
noncomputable def SequentialPostnikovSystem.lift (S : ObjectProperty C₁) [S.IsTriangulated]
    {X : ℕ → C₁} {d : ∀ n, X (n + 1) ⟶ X n} (P : SequentialPostnikovSystem X d)
    (hX : ∀ n, S (X n)) (hY : ∀ n, S (P.obj n)) :
    SequentialPostnikovSystem (fun n => (⟨X n, hX n⟩ : S.FullSubcategory))
      (fun n => ObjectProperty.homMk (d n)) where
  obj n := ⟨P.obj n, hY n⟩
  π n := ObjectProperty.homMk (P.π n)
  isIso_π_zero := by
    have : IsIso ((S.ι).map (ObjectProperty.homMk (P.π 0) :
        (⟨P.obj 0, hY 0⟩ : S.FullSubcategory) ⟶ ⟨X 0, hX 0⟩)) := by
      change IsIso (P.π 0)
      infer_instance
    exact isIso_of_fully_faithful S.ι _
  p n := ObjectProperty.homMk (P.p n)
  δ n := ObjectProperty.homMk (P.δ n ≫ ((S.ι.commShiftIso (1 : ℤ)).app
    (⟨P.obj (n + 1), hY (n + 1)⟩ : S.FullSubcategory)).inv)
  distinguished n := by
    change S.ι.mapTriangle.obj _ ∈ distTriang C₁
    refine isomorphic_distinguished _ (P.distinguished n) _
      (Triangle.isoMk _ _ (Iso.refl (P.obj (n + 1))) (Iso.refl (X (n + 1))) (Iso.refl (P.obj n))
        ?_ ?_ ?_)
    · exact (Category.comp_id _).trans (Category.id_comp (P.π (n + 1))).symm
    · exact (Category.comp_id _).trans (Category.id_comp (P.p n)).symm
    · simp [Functor.mapTriangle]
  p_comp_π n := by
    ext
    exact P.p_comp_π n

end CategoryTheory.Triangulated
