/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.TruncationHomology
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology

/-!
# Exact functors commute with the canonical truncations

Let `F : C ⥤ D` be an exact functor of abelian categories. The functor `D(C) ⥤ D(D)` that it induces
commutes with the cohomology functors, hence with the truncations `τ^{≤ n}` and `τ^{≥ n}`.

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryTruncLEIso`: `F(τ^{≤ n} X) ≅ τ^{≤ n} F(X)`, naturally
  in `X`.
* `CategoryTheory.Functor.mapDerivedCategoryTruncGEIso`: `F(τ^{≥ n} X) ≅ τ^{≥ n} F(X)`, naturally
  in `X`.

## References

* [Stacks Project, Tag 0118](https://stacks.math.columbia.edu/tag/0118)
-/

@[expose] public noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits DerivedCategory DerivedCategory.TStructure

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- If `Hⁱ(X) = 0`, then `Hⁱ(F(X)) = 0`. -/
theorem isZero_homologyFunctor_obj_mapDerivedCategory_obj {X : DerivedCategory C} (i : ℤ)
    (h : IsZero ((homologyFunctor C i).obj X)) :
    IsZero ((homologyFunctor D i).obj (F.mapDerivedCategory.obj X)) :=
  (F.map_isZero h).of_iso ((F.mapDerivedCategoryHomologyIso i).app X)

/-- The truncation `τ^{≤ n}` of the image of `τ^{≤ n} X ⟶ X` is an isomorphism. -/
theorem isIso_truncLE_map_mapDerivedCategory_map_truncLEι (X : DerivedCategory C) (n : ℤ) :
    IsIso ((t.truncLE n).map (F.mapDerivedCategory.map ((t.truncLEι n).app X))) := by
  refine (DerivedCategory.isIso_iff _ _).2 fun i ↦ ?_
  by_cases hi : i ≤ n
  · have := isIso_homologyFunctor_map_truncLEι_app (F.mapDerivedCategory.obj X) n i hi
    have := isIso_homologyFunctor_map_truncLEι_app
      (F.mapDerivedCategory.obj ((t.truncLE n).obj X)) n i hi
    have := isIso_homologyFunctor_map_truncLEι_app X n i hi
    have := (F.isIso_homologyFunctor_map_mapDerivedCategory_map_iff _ i).2
      (F.map_isIso ((homologyFunctor C i).map ((t.truncLEι n).app X)))
    exact IsIso.of_isIso_fac_right (homologyTruncLEIso_hom_naturality
      (F.mapDerivedCategory.map ((t.truncLEι n).app X)) n i hi)
  · have h (Y : DerivedCategory D) : IsZero ((homologyFunctor D i).obj ((t.truncLE n).obj Y)) :=
      have : ((t.truncLE n).obj Y).IsLE n := inferInstanceAs (t.IsLE ((t.truncLE n).obj Y) n)
      isZero_of_isLE _ n i (by lia)
    exact (h _).isIso (h _) _

/-- The truncation `τ^{≥ n}` of the image of `X ⟶ τ^{≥ n} X` is an isomorphism. -/
theorem isIso_truncGE_map_mapDerivedCategory_map_truncGEπ (X : DerivedCategory C) (n : ℤ) :
    IsIso ((t.truncGE n).map (F.mapDerivedCategory.map ((t.truncGEπ n).app X))) := by
  refine (DerivedCategory.isIso_iff _ _).2 fun i ↦ ?_
  by_cases hi : n ≤ i
  · have h := homologyTruncGEIso_hom_naturality
      (F.mapDerivedCategory.map ((t.truncGEπ n).app X)) n i hi
    have := isIso_homologyMap_truncGEπ_app n i hi X
    have := (F.isIso_homologyFunctor_map_mapDerivedCategory_map_iff _ i).2
      (F.map_isIso ((homologyFunctor C i).map ((t.truncGEπ n).app X)))
    exact IsIso.of_isIso_fac_left h.symm
  · have h (Y : DerivedCategory D) : IsZero ((homologyFunctor D i).obj ((t.truncGE n).obj Y)) :=
      have : ((t.truncGE n).obj Y).IsGE n := inferInstanceAs (t.IsGE ((t.truncGE n).obj Y) n)
      isZero_of_isGE _ n i (by lia)
    exact (h _).isIso (h _) _

/-- **An exact functor commutes with the truncations `τ^{≤ n}`**: the isomorphisms
`F(τ^{≤ n} X) ≅ τ^{≤ n} F(X)`, natural in `X`. -/
def mapDerivedCategoryTruncLEIso (n : ℤ) :
    t.truncLE n ⋙ F.mapDerivedCategory ≅ F.mapDerivedCategory ⋙ t.truncLE n :=
  have h₁ (X : DerivedCategory C) :
      IsIso ((t.truncLEι n).app (F.mapDerivedCategory.obj ((t.truncLE n).obj X))) :=
    have : ((t.truncLE n).obj X).IsLE n := inferInstanceAs (t.IsLE ((t.truncLE n).obj X) n)
    have : t.IsLE (F.mapDerivedCategory.obj ((t.truncLE n).obj X)) n :=
      (DerivedCategory.isLE_iff _ _).2 fun i hi ↦
        F.isZero_homologyFunctor_obj_mapDerivedCategory_obj i (isZero_of_isLE _ n i hi)
    inferInstance
  have h₂ := F.isIso_truncLE_map_mapDerivedCategory_map_truncLEι
  NatIso.ofComponents
    (fun X ↦ (asIso ((t.truncLEι n).app (F.mapDerivedCategory.obj ((t.truncLE n).obj X)))).symm ≪≫
      asIso ((t.truncLE n).map (F.mapDerivedCategory.map ((t.truncLEι n).app X))))
    fun {X Y} f ↦ by
      have e₁ := (t.truncLEι n).naturality (F.mapDerivedCategory.map ((t.truncLE n).map f))
      have e₂ := congrArg (fun g ↦ (t.truncLE n).map (F.mapDerivedCategory.map g))
        ((t.truncLEι n).naturality f)
      simp only [Functor.map_comp, Functor.id_map] at e₁ e₂
      simp only [Functor.comp_map, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
        Category.assoc]
      rw [IsIso.eq_inv_comp, ← reassoc_of% e₁, IsIso.hom_inv_id_assoc, e₂]

/-- **An exact functor commutes with the truncations `τ^{≥ n}`**: the isomorphisms
`F(τ^{≥ n} X) ≅ τ^{≥ n} F(X)`, natural in `X`. -/
def mapDerivedCategoryTruncGEIso (n : ℤ) :
    t.truncGE n ⋙ F.mapDerivedCategory ≅ F.mapDerivedCategory ⋙ t.truncGE n :=
  have h₁ (X : DerivedCategory C) :
      IsIso ((t.truncGEπ n).app (F.mapDerivedCategory.obj ((t.truncGE n).obj X))) :=
    have : ((t.truncGE n).obj X).IsGE n := inferInstanceAs (t.IsGE ((t.truncGE n).obj X) n)
    have : t.IsGE (F.mapDerivedCategory.obj ((t.truncGE n).obj X)) n :=
      (DerivedCategory.isGE_iff _ _).2 fun i hi ↦
        F.isZero_homologyFunctor_obj_mapDerivedCategory_obj i (isZero_of_isGE _ n i hi)
    inferInstance
  have h₂ := F.isIso_truncGE_map_mapDerivedCategory_map_truncGEπ
  Iso.symm <| NatIso.ofComponents
    (fun X ↦ asIso ((t.truncGE n).map (F.mapDerivedCategory.map ((t.truncGEπ n).app X))) ≪≫
      (asIso ((t.truncGEπ n).app (F.mapDerivedCategory.obj ((t.truncGE n).obj X)))).symm)
    fun {X Y} f ↦ by
      have e₁ := (t.truncGEπ n).naturality (F.mapDerivedCategory.map ((t.truncGE n).map f))
      have e₂ := congrArg (fun g ↦ (t.truncGE n).map (F.mapDerivedCategory.map g))
        ((t.truncGEπ n).naturality f)
      simp only [Functor.map_comp, Functor.id_map] at e₁ e₂
      simp only [Functor.comp_map, Iso.trans_hom, Iso.symm_hom, asIso_inv, asIso_hom,
        Category.assoc]
      rw [reassoc_of% e₂, cancel_epi, IsIso.comp_inv_eq, Category.assoc, e₁,
        IsIso.inv_hom_id_assoc]

end CategoryTheory.Functor
