/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/BaseChangeProjectionFormulaPointwise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.BaseChangeProjectionFormula
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap

/-!
# The base change map and the projection formula at one object

Let `Lf ⊣ Rf` be an adjunction and let `w : M ⋙ Lf ⟶ Lf ⋙ M'` be a natural transformation. Its mate
`M (Rf K) ⟶ Rf (M' K)` at one object `K` is determined by its transpose. If `M` and `M'` are
isomorphic to `TA(H, -)` and `TB(Lf H, -)` at the objects that occur, then the mate is the
projection formula map with the fixed factor on the left.

## Main results

* `DCAG.CategoryTheory.BaseChange.mateEquiv_app_eq_of_map_comp_counit`: a mate at one object is
  determined by its transpose
* `DCAG.CategoryTheory.BaseChange.mateEquiv_app_eq_adjunctionTensorMapSnd_of_app`: the mate as a
  projection formula map

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 08I9](https://stacks.math.columbia.edu/tag/08I9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.TwoSquare
open scoped CategoryTheory.Prod

namespace DCAG.CategoryTheory.BaseChange

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-! ### A mate is pinned at one object -/

section Pointwise

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  {Lf : A ⥤ B} {Rf : B ⥤ A} {M : A ⥤ A} {M' : B ⥤ B}

/-- Let `w : M ⋙ Lf ⟶ Lf ⋙ M'` be a natural transformation and let `Lf ⊣ Rf`. A morphism
`u : M (Rf K) ⟶ Rf (M' K)` with the transpose of the mate of `w` at `K` is the mate at `K`. -/
theorem mateEquiv_app_eq_of_map_comp_counit (adjf : Lf ⊣ Rf) (w : TwoSquare M Lf Lf M') (K : B)
    (u : M.obj (Rf.obj K) ⟶ Rf.obj (M'.obj K))
    (hu : Lf.map u ≫ adjf.counit.app (M'.obj K) =
      w.app (Rf.obj K) ≫ M'.map (adjf.counit.app K)) :
    (mateEquiv adjf adjf w).app K = u := by
  have hinj : ∀ a b : M.obj (Rf.obj K) ⟶ Rf.obj (M'.obj K),
      Lf.map a ≫ adjf.counit.app (M'.obj K) =
        Lf.map b ≫ adjf.counit.app (M'.obj K) → a = b := by
    intro a b h
    refine (adjf.homEquiv _ _).symm.injective ?_
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    exact h
  exact hinj _ _ ((mateEquiv_counit adjf adjf w K).trans hu.symm)

/-- The mate at `K` is a conjugate of `a` when `a` and the identifications are compatible with
`w` and the counit. -/
private theorem mateEquiv_app_eq_comp_of_counit (adjf : Lf ⊣ Rf) (w : TwoSquare M Lf Lf M') (K : B)
    {Y₂ Y₃ : B} {X' : A} (ι₁ : M.obj (Rf.obj K) ≅ X') (ι₂ : M'.obj (Lf.obj (Rf.obj K)) ≅ Y₂)
    (ι₃ : M'.obj K ≅ Y₃) (β : Lf.obj X' ⟶ Y₂) (c : Y₂ ⟶ Y₃) (a : X' ⟶ Rf.obj Y₃)
    (ha : Lf.map a ≫ adjf.counit.app Y₃ = β ≫ c)
    (hcompat : w.app (Rf.obj K) = Lf.map ι₁.hom ≫ β ≫ ι₂.inv)
    (hcounit : M'.map (adjf.counit.app K) ≫ ι₃.hom = ι₂.hom ≫ c) :
    (mateEquiv adjf adjf w).app K = ι₁.hom ≫ a ≫ Rf.map ι₃.inv := by
  refine mateEquiv_app_eq_of_map_comp_counit adjf w K _ ?_
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    adjf.counit_naturality ι₃.inv, reassoc_of% ha, hcompat, Category.assoc, Category.assoc]
  congr 2
  rw [Iso.comp_inv_eq, Category.assoc, hcounit, ι₂.inv_hom_id_assoc]

variable (adjf : Lf ⊣ Rf) (w : TwoSquare M Lf Lf M')
  (TA : A × A ⥤ A) (TB : B × B ⥤ B) (α : TA ⋙ Lf ⟶ Lf.prod Lf ⋙ TB) (H : A)

/-- Let `M` and `M'` be isomorphic to `TA(H, -)` and `TB(Lf H, -)` at the objects that occur. Then
the mate `M (Rf K) ⟶ Rf (M' K)` is the projection formula map with the counit in the second factor.
-/
theorem mateEquiv_app_eq_adjunctionTensorMapSnd_of_app (K : B)
    (ι₁ : M.obj (Rf.obj K) ≅ TA.obj (H, Rf.obj K))
    (ι₂ : M'.obj (Lf.obj (Rf.obj K)) ≅ TB.obj (Lf.obj H, Lf.obj (Rf.obj K)))
    (ι₃ : M'.obj K ≅ TB.obj (Lf.obj H, K))
    (hcompat : w.app (Rf.obj K) =
      Lf.map ι₁.hom ≫ α.app (H, Rf.obj K) ≫ ι₂.inv)
    (hcounit : M'.map (adjf.counit.app K) ≫ ι₃.hom =
      ι₂.hom ≫ TB.map (𝟙 (Lf.obj H) ×ₘ adjf.counit.app K)) :
    (mateEquiv adjf adjf w).app K =
      ι₁.hom ≫ adjunctionTensorMapSnd adjf TA TB α H K ≫
        Rf.map ι₃.inv := by
  exact mateEquiv_app_eq_comp_of_counit adjf w K ι₁ ι₂ ι₃ _ _ _
    (map_adjunctionTensorMapSnd_comp_counit adjf TA TB α H K) hcompat hcounit

end Pointwise

end DCAG.CategoryTheory.BaseChange

end
