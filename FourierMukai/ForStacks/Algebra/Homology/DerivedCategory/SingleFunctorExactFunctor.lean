/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryCompQh

/-!
# Objects placed in one degree under exact functors

Let `F`, `H` and `G` be exact functors of abelian categories with `F ⋙ H ≅ G`.  If `F(K)` is an
object `A` placed in degree `n`, then `G(K)` is `H(A)` placed in degree `n`.  When `H` is an
equivalence, the converse holds.

## Main results

* `CategoryTheory.Functor.nonempty_mapDerivedCategory_iso_singleFunctor_of_comp`: the direct
  statement.
* `CategoryTheory.Functor.nonempty_mapDerivedCategory_iso_singleFunctor_of_comp_equivalence`: the
  converse for an equivalence.
* `CategoryTheory.Functor.exists_mapDerivedCategory_iso_singleFunctor_iff_of_comp_equivalence`: for
  an equivalence, `F(K)` is an object with a property `P` placed in one degree if and only if
  `G(K)` is one with the corresponding property.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]
  [Abelian C₁] [Abelian C₂] [Abelian C₃]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃]

/-- If `F ⋙ H ≅ G` for exact functors `F`, `H`, `G` and `F(K)` is an object `A` placed in degree
`n`, then `G(K)` is `H(A)` placed in degree `n`. -/
theorem nonempty_mapDerivedCategory_iso_singleFunctor_of_comp {F : C₁ ⥤ C₂} {H : C₂ ⥤ C₃}
    {G : C₁ ⥤ C₃} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ⋙ H ≅ G) {K : DerivedCategory C₁} {n : ℤ} {A : C₂}
    (h : Nonempty (F.mapDerivedCategory.obj K ≅ (DerivedCategory.singleFunctor C₂ n).obj A)) :
    Nonempty (G.mapDerivedCategory.obj K ≅
      (DerivedCategory.singleFunctor C₃ n).obj (H.obj A)) := by
  obtain ⟨i⟩ := h
  exact ⟨(mapDerivedCategoryCompIsoOfIso e).app K ≪≫ H.mapDerivedCategory.mapIso i ≪≫
    (H.mapDerivedCategorySingleFunctor n).app A⟩

/-- If `F ⋙ E.functor ≅ G` for exact functors `F`, `G` and an equivalence `E`, and `G(K)` is an
object `A` placed in degree `n`, then `F(K)` is `E⁻¹(A)` placed in degree `n`. -/
theorem nonempty_mapDerivedCategory_iso_singleFunctor_of_comp_equivalence {F : C₁ ⥤ C₂}
    (E : C₂ ≌ C₃) {G : C₁ ⥤ C₃}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ⋙ E.functor ≅ G) {K : DerivedCategory C₁} {n : ℤ} {A : C₃}
    (h : Nonempty (G.mapDerivedCategory.obj K ≅ (DerivedCategory.singleFunctor C₃ n).obj A)) :
    Nonempty (F.mapDerivedCategory.obj K ≅
      (DerivedCategory.singleFunctor C₂ n).obj (E.inverse.obj A)) := by
  have : E.inverse.Additive := additive_of_preserves_binary_products _
  exact nonempty_mapDerivedCategory_iso_singleFunctor_of_comp
    (isoWhiskerRight e.symm E.inverse ≪≫ associator _ _ _ ≪≫
      isoWhiskerLeft F E.unitIso.symm ≪≫ rightUnitor F) h

/-- Let `F ⋙ E.functor ≅ G` for exact functors `F`, `G` and an equivalence `E` under which the
objects with the properties `P` and `Q` correspond.  Then `G(K)` is an object with the property `Q`
placed in one degree if and only if `F(K)` is an object with the property `P` placed in one
degree. -/
theorem exists_mapDerivedCategory_iso_singleFunctor_iff_of_comp_equivalence {F : C₁ ⥤ C₂}
    (E : C₂ ≌ C₃) {G : C₁ ⥤ C₃}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ⋙ E.functor ≅ G) {P : ObjectProperty C₂} {Q : ObjectProperty C₃}
    [Q.IsClosedUnderIsomorphisms] (hPQ : ∀ A, Q (E.functor.obj A) ↔ P A) (K : DerivedCategory C₁) :
    (∃ (n : ℤ) (A : C₃), Q A ∧
        Nonempty (G.mapDerivedCategory.obj K ≅ (DerivedCategory.singleFunctor C₃ n).obj A)) ↔
      ∃ (n : ℤ) (A : C₂), P A ∧
        Nonempty (F.mapDerivedCategory.obj K ≅ (DerivedCategory.singleFunctor C₂ n).obj A) := by
  have : E.functor.Additive := additive_of_preserves_binary_products _
  exact ⟨fun ⟨n, A, hA, h⟩ ↦ ⟨n, E.inverse.obj A,
      (hPQ _).1 (Q.prop_of_iso (E.counitIso.app A).symm hA),
      nonempty_mapDerivedCategory_iso_singleFunctor_of_comp_equivalence E e h⟩,
    fun ⟨n, A, hA, h⟩ ↦ ⟨n, E.functor.obj A, (hPQ A).2 hA,
      nonempty_mapDerivedCategory_iso_singleFunctor_of_comp e h⟩⟩

end CategoryTheory.Functor
