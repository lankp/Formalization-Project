/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/HomFromSingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories

/-!
# Morphisms from an object in degree zero

## Main results

* `CategoryTheory.Pretriangulated.Triangle.bijective_comp_mor₂`: if there is no nonzero morphism
  from `X` to `T₁` and `T₁⟦1⟧`, then composition with `T₂ ⟶ T₃` is a bijection
  `Hom(X, T₂) → Hom(X, T₃)`.
* `DerivedCategory.bijective_homologyFunctor_map_singleFunctor`: `H⁰` is bijective on
  `Hom(A[0], E)`, if every morphism from `A[0]` to `τ^{≤ -1} E` and to `(τ^{≤ -1} E)⟦1⟧` is zero.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

universe w v u

namespace CategoryTheory.Pretriangulated

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]

/-- Let `T` be a distinguished triangle and `X` an object such that `Hom(X, T₁)` and `Hom(X, T₁⟦1⟧)`
are zero. Then composition with `T₂ ⟶ T₃` is a bijection `Hom(X, T₂) → Hom(X, T₃)`. -/
lemma Triangle.bijective_comp_mor₂ (T : Triangle D) (hT : T ∈ distTriang D) (X : D)
    (h₁ : ∀ f : X ⟶ T.obj₁, f = 0)
    (h₂ : ∀ f : X ⟶ T.obj₁⟦(1 : ℤ)⟧, f = 0) :
    Function.Bijective (fun f : X ⟶ T.obj₂ ↦ f ≫ T.mor₂) := by
  refine ⟨fun f f' hf ↦ sub_eq_zero.1 ?_, fun g ↦ ?_⟩
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT (f - f')
      ((Preadditive.sub_comp _ _ _).trans (sub_eq_zero.2 hf))
    exact hg.trans ((congrArg (· ≫ T.mor₁) (h₁ g)).trans zero_comp)
  · obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ T hT g (h₂ _)
    exact ⟨f, hf.symm⟩

end CategoryTheory.Pretriangulated

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open TStructure

/-- Let `P` be a class of objects of `D(C)` stable under the truncations `τ^{≤ n}` and the shift by
`1`, such that every morphism from `A[0]` to an object of `P` in degrees `≤ -1` is zero. Then `H⁰`
is bijective on `Hom(A[0], E)` for `E` in `P`. -/
theorem bijective_homologyFunctor_map_singleFunctor (A : C) (P : ObjectProperty (DerivedCategory C))
    (hPle : ∀ (X : DerivedCategory C) (n : ℤ), P X → P ((t.truncLE n).obj X))
    (hPshift : ∀ (X : DerivedCategory C), P X → P (X⟦(1 : ℤ)⟧))
    (hP : ∀ (X : DerivedCategory C), P X → X.IsLE (-1) →
      ∀ f : (singleFunctor C 0).obj A ⟶ X, f = 0)
    (E : DerivedCategory C) (hE : P E) :
    Function.Bijective (fun x : (singleFunctor C 0).obj A ⟶ E ↦ (homologyFunctor C 0).map x) := by
  let T := (t.triangleLEGE (-1) 0 (by lia)).obj E
  have hT : T ∈ distTriang _ := t.triangleLEGE_distinguished (-1) 0 (by lia) E
  have : T.obj₁.IsLE (-1) := inferInstanceAs (((t.truncLE (-1)).obj E).IsLE (-1))
  have : (T.obj₁⟦(1 : ℤ)⟧).IsLE (-2) := t.isLE_shift _ (-1) 1 (-2) (by lia)
  have : IsIso ((homologyFunctor C 0).map T.mor₂) := isIso_homologyMap_truncGEπ_app 0 0 le_rfl E
  have hP₁ : P T.obj₁ := hPle E (-1) hE
  have h := Triangle.bijective_comp_mor₂ T hT ((singleFunctor C 0).obj A) (hP _ hP₁ inferInstance)
    (hP _ (hPshift _ hP₁) (t.isLE_of_le _ (-2) (-1) (by lia)))
  exact ((homologyFunctor C 0).bijective_map_iff_of_postcomp _ h).1
    (bijective_homologyFunctor_map_of_isLE_of_isGE _ ((t.truncGE 0).obj E) 0)

end DerivedCategory

end
