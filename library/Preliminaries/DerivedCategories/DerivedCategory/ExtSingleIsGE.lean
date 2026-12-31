/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ExtSingleIsGE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents

/-!
# Extensions of an object by an object of `D^{≥ m}`

## Main definitions

* `DerivedCategory.extSingleLinearEquivOfIsGE`: for an object `F` of an `R`-linear abelian category
  and `K` in `D^{≥ m}`, the `R`-linear isomorphism `Ext^m(F[0], K) ≃ₗ[R] Hom(F, H^m(K))`.

## References

* [Stacks Project, Tag 06XS](https://stacks.math.columbia.edu/tag/06XS)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

namespace DerivedCategory

variable (R : Type*) [Ring R] {C : Type*} [Category C] [Abelian C] [Linear R C]
  [HasDerivedCategory C]

/-- The map `Ext^m(F[0], K) → Hom(F, H^m(K))` given by cohomology in degree `0`. -/
def extSingleToHom (F : C) (K : DerivedCategory C) (m : ℤ)
    (α : DerivedCategory.Ext ((singleFunctor C 0).obj F) K m) : F ⟶ (homologyFunctor C m).obj K :=
  (singleFunctorCompHomologyFunctorIso C 0).inv.app F ≫
    (homologyFunctor C 0).shiftMap α 0 m (add_zero m)

/-- For `K` in `D^{≥ m}`, the `R`-linear isomorphism `Ext^m(F[0], K) ≃ₗ[R] Hom(F, H^m(K))` ([Stacks,
Tag 06XS]). -/
def extSingleLinearEquivOfIsGE (F : C) (K : DerivedCategory C) (m : ℤ) [K.IsGE m] :
    DerivedCategory.Ext ((singleFunctor C 0).obj F) K m ≃ₗ[R]
      (F ⟶ (homologyFunctor C m).obj K) :=
  have : Functor.Linear R ((homologyFunctor C 0).shift (0 : ℤ)) := homologyFunctor_linear R 0
  LinearEquiv.ofBijective
    { toFun := extSingleToHom F K m
      map_add' α₁ α₂ := by
        simp only [extSingleToHom, Functor.shiftMap, Functor.map_add, Preadditive.add_comp]
        exact Preadditive.comp_add _ _ _ _ _ _
      map_smul' r α := by
        simp only [extSingleToHom, Functor.shiftMap, Functor.map_smul, Linear.smul_comp]
        exact Linear.comp_smul _ _ _ _ _ _ }
    (by
      let e := (singleFunctorCompHomologyFunctorIso C 0).app F
      have h := bijective_homologyFunctor_shiftMap_of_isLE_of_isGE ((singleFunctor C 0).obj F) K
        0 m m m (add_zero m) le_rfl
      refine ⟨fun α₁ α₂ hα ↦ h.1 ((e.cancel_iso_inv_left _ _).1 hα), fun g ↦ ?_⟩
      obtain ⟨α, hα⟩ := h.2 (e.hom ≫ g)
      exact ⟨α, (congrArg (e.inv ≫ ·) hα).trans (e.inv_hom_id_assoc g)⟩)

/-- The isomorphism `extSingleLinearEquivOfIsGE` is the map `extSingleToHom`. -/
@[simp]
theorem extSingleLinearEquivOfIsGE_apply (F : C) (K : DerivedCategory C) (m : ℤ) [K.IsGE m]
    (α : DerivedCategory.Ext ((singleFunctor C 0).obj F) K m) :
    extSingleLinearEquivOfIsGE R F K m α = extSingleToHom F K m α :=
  rfl

end DerivedCategory
