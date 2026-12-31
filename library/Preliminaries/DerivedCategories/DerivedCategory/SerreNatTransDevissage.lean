/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/SerreNatTransDevissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds

/-!
# Natural transformations of functors that are exact on `D_P(A)`

Let `P` be a property of objects of an abelian category `A` that contains the zero objects.  Let
`τ : F₁ ⟶ F₂` be a natural transformation of triangulated functors `D(A) ⥤ D(B)` that carry the
objects of `D_P(A)` in degrees `≤ n` or `≥ n` to such objects, for all `n`.  If `τ` is an
isomorphism at `M[-i]` for all `M` in `P` and all `i`, then it is one at every object of `D_P(A)`,
bounded or not.

## Main results

* `DerivedCategory.isIso_app_of_derivedCategoryB`: this statement.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategoryB

namespace DerivedCategory

variable {A B : Type*} [Category A] [Abelian A] [Category B] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] (P : ObjectProperty A)
  [P.IsClosedUnderIsomorphisms] [P.ContainsZero]

/-- Let `F` carry the objects of `D_P(A)` in degrees `≤ n` to objects in degrees `≤ n`, for all `n`.
Then `Hⁱ(F(E)) ⟶ Hⁱ(F(τ^{≥i} E))` is an isomorphism for `E` in `D_P(A)`. -/
theorem isIso_homologyFunctor_map_map_truncGEπ_app
    (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ E : DerivedCategory A, derivedCategoryB P E → ∀ n : ℤ, E.IsLE n → (F.obj E).IsLE n)
    (E : DerivedCategory A) (hE : derivedCategoryB P E) (i : ℤ) :
    IsIso ((homologyFunctor B i).map (F.map ((TStructure.t.truncGEπ i).app E))) :=
  isIso_homologyMap_mor₂_of_isLE₁ _
    (F.map_distinguished _ (TStructure.t.triangleLEGE_distinguished (i - 1) i (by lia) E)) i (i - 1)
    (hF _ (fun j ↦ DCAG.SmallDerivedCategory.prop_homologyFunctor_truncLE_obj P E hE (i - 1) j) _
      (inferInstanceAs (TStructure.t.IsLE _ (i - 1)))) (by lia)

/-- Let `F` carry the objects of `D_P(A)` in degrees `≥ n` to objects in degrees `≥ n`, for all `n`.
Then `Hⁱ(F(τ^{≤i} E)) ⟶ Hⁱ(F(E))` is an isomorphism for `E` in `D_P(A)`. -/
theorem isIso_homologyFunctor_map_map_truncLEι_app
    (F : DerivedCategory A ⥤ DerivedCategory B) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ E : DerivedCategory A, derivedCategoryB P E → ∀ n : ℤ, E.IsGE n → (F.obj E).IsGE n)
    (E : DerivedCategory A) (hE : derivedCategoryB P E) (i : ℤ) :
    IsIso ((homologyFunctor B i).map (F.map ((TStructure.t.truncLEι i).app E))) :=
  isIso_homologyMap_mor₁_of_isGE₃ _
    (F.map_distinguished _ (TStructure.t.triangleLEGE_distinguished i (i + 1) rfl E)) i (i + 1)
    (hF _ (fun j ↦ DCAG.SmallDerivedCategory.prop_homologyFunctor_truncGE_obj P E hE (i + 1) j) _
      (inferInstanceAs (TStructure.t.IsGE _ (i + 1)))) (by lia)

/-- Let `F₁` and `F₂` carry the objects of `D_P(A)` in degrees `≤ n` or `≥ n` to such objects, for
all `n`.  If `τ : F₁ ⟶ F₂` is an isomorphism at `M[-i]` for all `M` in `P` and all `i`, then it is
one at every object of `D_P(A)`. -/
theorem isIso_app_of_derivedCategoryB
    {F₁ F₂ : DerivedCategory A ⥤ DerivedCategory B} [F₁.CommShift ℤ] [F₁.IsTriangulated]
    [F₂.CommShift ℤ] [F₂.IsTriangulated] (τ : F₁ ⟶ F₂)
    (hLE₁ : ∀ E : DerivedCategory A, derivedCategoryB P E → ∀ n : ℤ, E.IsLE n → (F₁.obj E).IsLE n)
    (hGE₁ : ∀ E : DerivedCategory A, derivedCategoryB P E → ∀ n : ℤ, E.IsGE n → (F₁.obj E).IsGE n)
    (hLE₂ : ∀ E : DerivedCategory A, derivedCategoryB P E → ∀ n : ℤ, E.IsLE n → (F₂.obj E).IsLE n)
    (hGE₂ : ∀ E : DerivedCategory A, derivedCategoryB P E → ∀ n : ℤ, E.IsGE n → (F₂.obj E).IsGE n)
    (hs : ∀ (M : A) (i : ℤ), P M → IsIso (τ.app ((singleFunctor A i).obj M)))
    (E : DerivedCategory A) (hE : derivedCategoryB P E) : IsIso (τ.app E) := by
  rw [isIso_iff]
  intro i
  let E₁ := (TStructure.t.truncGE i).obj E
  have hE₁ : derivedCategoryB P E₁ := fun j ↦
    DCAG.SmallDerivedCategory.prop_homologyFunctor_truncGE_obj P E hE i j
  obtain ⟨e⟩ := DCAG.TruncationLevel.nonempty_iso_singleFunctor_truncLTGE i E
  have : IsIso (τ.app ((TStructure.t.truncLE i).obj E₁)) :=
    (NatTrans.isIso_app_iff_of_iso τ e).2 (hs _ i (hE i))
  have h₁ := isIso_homologyFunctor_map_map_truncGEπ_app P F₁ hLE₁ E hE i
  have h₂ := isIso_homologyFunctor_map_map_truncGEπ_app P F₂ hLE₂ E hE i
  have h₁' := isIso_homologyFunctor_map_map_truncLEι_app P F₁ hGE₁ E₁ hE₁ i
  have h₂' := isIso_homologyFunctor_map_map_truncLEι_app P F₂ hGE₂ E₁ hE₁ i
  exact (τ.isIso_map_app_iff (homologyFunctor B i) _ h₁ h₂).2
    ((τ.isIso_map_app_iff (homologyFunctor B i) _ h₁' h₂').1
      ((homologyFunctor B i).map_isIso (τ.app ((TStructure.t.truncLE i).obj E₁))))

end DerivedCategory
