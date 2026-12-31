/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/KInjective/RightDerivedCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Injectives.KInjective.FunctorialResolution

/-!
# Right derived functors and K-injective complexes

Let `C` be a Grothendieck abelian category.

## Main definitions

* `DCAG.Injectives.complexUnit`: the unit of a right derived functor, on complexes.

## Main results

* `DCAG.Injectives.rightDerivedUnit_isIso_at_kInjective`: the unit of a right derived functor is an
  isomorphism at a K-injective complex.
* `DCAG.Injectives.rightDerived_of_kInjective_units`: this property characterizes the right derived
  functor.
* `DCAG.Injectives.isIso_natTrans_of_kInjective`: a natural transformation of functors on the
  derived category is an isomorphism if it is one at every K-injective complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u vH uH vD uD w wD wE

namespace DCAG.Injectives

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w, v, u} C]

variable [HasDerivedCategory.{wD} C] {H : Type uH} [Category.{vH} H]

/-- The unit of a right-derived functor is an isomorphism at a K-injective complex. -/
theorem rightDerivedUnit_isIso_at_kInjective
    (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H) (RF : DerivedCategory C ⥤ H)
    (α : F ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso (α.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    F (exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C))).2 _ RF α I inferInstance

/-- A natural transformation of functors on the derived category is an isomorphism if it is one at
every K-injective complex. -/
theorem isIso_natTrans_of_kInjective {F G : DerivedCategory C ⥤ H} (τ : F ⟶ G)
    (h : ∀ (I : CochainComplex C ℤ) [I.IsKInjective],
      IsIso (τ.app (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)))) : IsIso τ := by
  suffices ∀ K, IsIso (τ.app K) from NatIso.isIso_of_isIso_app τ
  intro K
  rw [← NatTrans.isIso_app_iff_of_iso τ (DerivedCategory.Qh.objObjPreimageIso K)]
  obtain ⟨L, hL⟩ := HomotopyCategory.quotient_obj_surjective
    (DerivedCategory.Qh.objPreimage K)
  rw [← hL]
  obtain ⟨I, q, hI, hq⟩ := exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C) L
  have hqi : IsIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map q)) := by
    apply Localization.inverts DerivedCategory.Qh
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
    rwa [HomotopyCategory.quotient_map_mem_quasiIso_iff]
  rw [NatTrans.isIso_app_iff_of_iso τ (asIso (DerivedCategory.Qh.map
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map q)))]
  exact h I

/-- If a natural transformation `F ⟶ Qh ⋙ RF` is an isomorphism at every K-injective complex, then
it makes `RF` a right derived functor of `F`. -/
theorem rightDerived_of_kInjective_units
    (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H)
    [F.HasRightDerivedFunctor (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    (RF : DerivedCategory C ⥤ H) (α : F ⟶ DerivedCategory.Qh ⋙ RF)
    (h : ∀ (I : CochainComplex C ℤ) [I.IsKInjective],
      IsIso (α.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I))) :
    RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) := by
  let R := F.totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  let β := F.totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  rw [Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc R β
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) RF α]
  apply isIso_natTrans_of_kInjective
  intro I _
  have := rightDerivedUnit_isIso_at_kInjective F R β I
  exact (isIso_comp_left_iff (β.app _) _).mp
    (R.rightDerived_fac_app β (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) RF α
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) ▸ h I)

/-! ### The unit on complexes -/

section ComplexUnit

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wE} D]

/-- The unit of a right derived functor on complexes, with values in the homotopy category. -/
noncomputable def homotopyUnit (F : C ⥤ D) [F.Additive]
    (RF : DerivedCategory C ⥤ DerivedCategory D)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF) :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (HomotopyCategory.quotient D (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⟶
      (HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙ RF where
  app K := α.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)
  naturality _ _ f := α.naturality ((HomotopyCategory.quotient _ _).map f)

/-- The unit of a right derived functor on complexes. -/
noncomputable def complexUnit (F : C ⥤ D) [F.Additive]
    (RF : DerivedCategory C ⥤ DerivedCategory D)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF) :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ RF :=
  Functor.whiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.quotientCompQhIso D).inv ≫
    homotopyUnit F RF α ≫ Functor.whiskerRight (DerivedCategory.quotientCompQhIso C).hom RF

omit [IsGrothendieckAbelian.{w, v, u} C] in
/-- The value of `complexUnit` at a complex is the value of the unit, composed with the two
comparison isomorphisms. -/
lemma complexUnit_app (F : C ⥤ D) [F.Additive]
    (RF : DerivedCategory C ⥤ DerivedCategory D)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF) (K : CochainComplex C ℤ) :
    (complexUnit F RF α).app K =
      (DerivedCategory.quotientCompQhIso D).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        α.app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) ≫
          RF.map ((DerivedCategory.quotientCompQhIso C).hom.app K) :=
  rfl

variable (F : C ⥤ D) [F.Additive] (RF : DerivedCategory C ⥤ DerivedCategory D)
  (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

/-- The unit on complexes is an isomorphism at a K-injective complex. -/
lemma isIso_complexUnit_app (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso ((complexUnit F RF α).app I) := by
  have := rightDerivedUnit_isIso_at_kInjective _ RF α I
  rw [complexUnit_app]
  exact IsIso.comp_isIso' ((DerivedCategory.quotientCompQhIso D).symm.app _).isIso_hom
    (IsIso.comp_isIso' this
      (RF.mapIso ((DerivedCategory.quotientCompQhIso C).app I)).isIso_hom)

end ComplexUnit

end DCAG.Injectives
