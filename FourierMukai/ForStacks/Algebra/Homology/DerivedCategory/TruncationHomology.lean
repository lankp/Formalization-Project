/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.CanonicalDeltaFunctor
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-!
# Cohomology of the truncations of the canonical t-structure

For the canonical t-structure on the derived category of an abelian category, the truncation
morphisms `X ⟶ τ^{≥ n} X` and `τ^{≤ n} X ⟶ X` induce isomorphisms on cohomology in the degrees
`≥ n` and `≤ n` respectively.  For `τ^{≥ n}` this is AxiomMath's
`DerivedCategory.isIso_homologyMap_truncGEπ_app`; this file has the case of `τ^{≤ n}` and the
isomorphisms, with their naturality.

## Main definitions

* `DerivedCategory.homologyTruncGEIso`, `DerivedCategory.homologyTruncLEIso`: the isomorphisms
  on cohomology induced by the truncation morphisms.

## Main results

* `DerivedCategory.isIso_homologyFunctor_map_truncLEι_app`: the cohomology of `τ^{≤ n} X`.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open TStructure (t)

/-- The truncation morphism `τ^{≤ n} X ⟶ X` induces an isomorphism on `Hⁱ` for `i ≤ n`. -/
lemma isIso_homologyFunctor_map_truncLEι_app (X : DerivedCategory C) (n i : ℤ) (hi : i ≤ n) :
    IsIso ((homologyFunctor C i).map ((t.truncLEι n).app X)) :=
  have : ((t.triangleLEGE n (n + 1) rfl).obj X).obj₃.IsGE (n + 1) :=
    inferInstanceAs (t.IsGE ((t.truncGE (n + 1)).obj X) (n + 1))
  isIso_homology_mor₁ _ (t.triangleLEGE_distinguished n (n + 1) rfl X) i
    (isZero_of_isGE _ (n + 1) i (by lia)) (isZero_of_isGE _ (n + 1) (i - 1) (by lia))

/-- The isomorphism `Hⁱ(X) ≅ Hⁱ(τ^{≥ n} X)` for `n ≤ i`, induced by the truncation morphism. -/
noncomputable def homologyTruncGEIso (X : DerivedCategory C) (n i : ℤ) (hi : n ≤ i) :
    (homologyFunctor C i).obj X ≅ (homologyFunctor C i).obj ((t.truncGE n).obj X) :=
  have := isIso_homologyMap_truncGEπ_app n i hi X
  asIso ((homologyFunctor C i).map ((t.truncGEπ n).app X))

/-- For `n ≤ i`, the isomorphism `Hⁱ(X) ≅ Hⁱ(τ^{≥ n} X)` is the map induced on cohomology by the
truncation morphism `X ⟶ τ^{≥ n} X`. -/
@[simp]
lemma homologyTruncGEIso_hom (X : DerivedCategory C) (n i : ℤ) (hi : n ≤ i) :
    (homologyTruncGEIso X n i hi).hom = (homologyFunctor C i).map ((t.truncGEπ n).app X) :=
  rfl

/-- The isomorphism `Hⁱ(τ^{≤ n} X) ≅ Hⁱ(X)` for `i ≤ n`, induced by the truncation morphism. -/
noncomputable def homologyTruncLEIso (X : DerivedCategory C) (n i : ℤ) (hi : i ≤ n) :
    (homologyFunctor C i).obj ((t.truncLE n).obj X) ≅ (homologyFunctor C i).obj X :=
  have := isIso_homologyFunctor_map_truncLEι_app X n i hi
  asIso ((homologyFunctor C i).map ((t.truncLEι n).app X))

/-- For `i ≤ n`, the isomorphism `Hⁱ(τ^{≤ n} X) ≅ Hⁱ(X)` is the map induced on cohomology by the
truncation morphism `τ^{≤ n} X ⟶ X`. -/
@[simp]
lemma homologyTruncLEIso_hom (X : DerivedCategory C) (n i : ℤ) (hi : i ≤ n) :
    (homologyTruncLEIso X n i hi).hom = (homologyFunctor C i).map ((t.truncLEι n).app X) :=
  rfl

/-- The isomorphisms `Hⁱ(X) ≅ Hⁱ(τ^{≥ n} X)` are natural in `X`. -/
@[reassoc]
lemma homologyTruncGEIso_hom_naturality {X Y : DerivedCategory C} (f : X ⟶ Y) (n i : ℤ)
    (hi : n ≤ i) :
    (homologyFunctor C i).map f ≫ (homologyTruncGEIso Y n i hi).hom =
      (homologyTruncGEIso X n i hi).hom ≫ (homologyFunctor C i).map ((t.truncGE n).map f) := by
  rw [homologyTruncGEIso_hom, homologyTruncGEIso_hom, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ ((t.truncGEπ n).naturality f)

/-- The inverses of the isomorphisms `Hⁱ(X) ≅ Hⁱ(τ^{≥ n} X)` are natural in `X`. -/
@[reassoc]
lemma homologyTruncGEIso_inv_naturality {X Y : DerivedCategory C} (f : X ⟶ Y) (n i : ℤ)
    (hi : n ≤ i) :
    (homologyFunctor C i).map ((t.truncGE n).map f) ≫ (homologyTruncGEIso Y n i hi).inv =
      (homologyTruncGEIso X n i hi).inv ≫ (homologyFunctor C i).map f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, homologyTruncGEIso_hom_naturality]

/-- The isomorphisms `Hⁱ(τ^{≤ n} X) ≅ Hⁱ(X)` are natural in `X`. -/
@[reassoc]
lemma homologyTruncLEIso_hom_naturality {X Y : DerivedCategory C} (f : X ⟶ Y) (n i : ℤ)
    (hi : i ≤ n) :
    (homologyFunctor C i).map ((t.truncLE n).map f) ≫ (homologyTruncLEIso Y n i hi).hom =
      (homologyTruncLEIso X n i hi).hom ≫ (homologyFunctor C i).map f := by
  rw [homologyTruncLEIso_hom, homologyTruncLEIso_hom, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ ((t.truncLEι n).naturality f)

end DerivedCategory
