/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/UnitComplexMapsOverAnObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.ModulesOnSites.ExtensionByZeroGenerators
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence

/-!
# Morphisms from the structure sheaf in degree zero, over an object of a site

Let `O` be a sheaf of rings on a small site, `U` an object and `A` a complex of `O`-modules. The
morphisms of complexes `O|_U[0] ⟶ A|_U` are the sections `s` of `A^0` over `U` with `d(s) = 0`.

## Main definitions

* `SheafOfModules.cocycleHomOver`: the morphism of complexes of such a section.
* `SheafOfModules.cocycleOfOver`: the section of a morphism of complexes.

## Main results

* `SheafOfModules.cocycleOfOver_cocycleHomOver`, `SheafOfModules.eq_cocycleHomOver`: the two
  constructions are inverse to each other.

## References

* [Stacks Project, Tag 0FPV](https://stacks.math.columbia.edu/tag/0FPV)
* [Stacks Project, Tag 03EW](https://stacks.math.columbia.edu/tag/03EW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace SheafOfModules

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (O : Sheaf J RingCat.{u})
  [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{u}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The morphism `O|_U ⟶ M|_U` that sends `1` to a section `s` of `M` over `U`. -/
def unitHomOver (M : SheafOfModules.{u} O) (U : C) (s : M.val.obj (op U)) :
    SheafOfModules.unit (O.over U) ⟶ M.over U :=
  (unitHomEquiv (M.over U)).symm (overSections O M U s)

omit [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{u}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The morphism `unitHomOver O M U s` sends `1` to `s`. -/
theorem unitHomOver_val_app_id (M : SheafOfModules.{u} O) (U : C) (s : M.val.obj (op U)) :
    (unitHomOver O M U s).val.app (op (Over.mk (𝟙 U)))
      (1 : (O.over U).obj.obj (op (Over.mk (𝟙 U)))) = s :=
  (unitHomEquiv_symm_val_app_one (M.over U) (overSections O M U s) _).trans
    (overSections_eval_id O M U s)

omit [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{u}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- A morphism `O|_U ⟶ M|_U` is determined by the image of `1` over `U`. -/
theorem unitHom_ext_over {M : SheafOfModules.{u} O} {U : C}
    {f g : SheafOfModules.unit (O.over U) ⟶ M.over U}
    (h : f.val.app (op (Over.mk (𝟙 U))) (1 : (O.over U).obj.obj (op (Over.mk (𝟙 U)))) =
      g.val.app (op (Over.mk (𝟙 U))) (1 : (O.over U).obj.obj (op (Over.mk (𝟙 U))))) :
    f = g := by
  refine (unitHomEquiv (M.over U)).injective ((overSectionsEquiv O M U).symm.injective ?_)
  change (unitHomEquiv (M.over U) f).val (op (Over.mk (𝟙 U))) =
    (unitHomEquiv (M.over U) g).val (op (Over.mk (𝟙 U)))
  rw [unitHomEquiv_apply_coe, unitHomEquiv_apply_coe]
  exact h

omit [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{u}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The morphism `unitHomOver` is natural in `M`. -/
theorem unitHomOver_comp {M N : SheafOfModules.{u} O} (U : C) (s : M.val.obj (op U))
    (g : M ⟶ N) :
    unitHomOver O M U s ≫ (overFunctor O U).map g = unitHomOver O N U (g.val.app (op U) s) :=
  unitHom_ext_over O (by
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, unitHomOver_val_app_id]
    exact congrArg (fun t => g.val.app (op U) t) (unitHomOver_val_app_id O M U s))

/-- The complex `O|_U[0]`. -/
def unitComplexOver (U : C) : CochainComplex (SheafOfModules.{u} (O.over U)) ℤ :=
  (HomologicalComplex.single (SheafOfModules.{u} (O.over U)) (ComplexShape.up ℤ) 0).obj
    (SheafOfModules.unit (O.over U))

/-- The restriction of `O[0]` to the slice over `U` is `O|_U[0]`. -/
def overFunctorUnitComplexIso (U : C) :
    ((overFunctor O U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single (SheafOfModules.{u} O) (ComplexShape.up ℤ) 0).obj
          (SheafOfModules.unit O)) ≅
      unitComplexOver O U :=
  (HomologicalComplex.singleMapHomologicalComplex (overFunctor O U) (ComplexShape.up ℤ) 0).app
      (SheafOfModules.unit O) ≪≫
    (HomologicalComplex.single (SheafOfModules.{u} (O.over U)) (ComplexShape.up ℤ) 0).mapIso
      (overFunctorUnitIso O U)

/-- The morphism of complexes `O|_U[0] ⟶ A|_U` of a section `s` of `A^0` over `U` with `d(s) = 0`.
-/
def cocycleHomOver (A : CochainComplex (SheafOfModules.{u} O) ℤ) (U : C)
    (s : (A.X 0).val.obj (op U)) (hs : (A.d 0 1).val.app (op U) s = 0) :
    unitComplexOver O U ⟶
      ((overFunctor O U).mapHomologicalComplex (ComplexShape.up ℤ)).obj A :=
  HomologicalComplex.mkHomFromSingle (unitHomOver O (A.X 0) U s) (fun k hk => by
    obtain rfl : k = 1 := by simpa using hk.symm
    refine unitHom_ext_over O ?_
    exact (congrArg (fun φ : SheafOfModules.unit (O.over U) ⟶ (overFunctor O U).obj (A.X 1) ↦
      φ.val.app (op (Over.mk (𝟙 U)))
      (1 : (O.over U).obj.obj (op (Over.mk (𝟙 U))))) (unitHomOver_comp O U s (A.d 0 1))).trans
        ((unitHomOver_val_app_id ..).trans hs))

/-- The component of `cocycleHomOver` in degree zero is `unitHomOver`. -/
theorem cocycleHomOver_f (A : CochainComplex (SheafOfModules.{u} O) ℤ) (U : C)
    (s : (A.X 0).val.obj (op U)) (hs : (A.d 0 1).val.app (op U) s = 0) :
    (cocycleHomOver O A U s hs).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (SheafOfModules.unit (O.over U))).hom ≫ unitHomOver O (A.X 0) U s :=
  HomologicalComplex.mkHomFromSingle_f _ _

/-- The section of `A^0` over `U` that is the image of `1` under a morphism of complexes `O|_U[0] ⟶
A|_U`. -/
def cocycleOfOver {A : CochainComplex (SheafOfModules.{u} O) ℤ} {U : C}
    (β : unitComplexOver O U ⟶
      ((overFunctor O U).mapHomologicalComplex (ComplexShape.up ℤ)).obj A) :
    (A.X 0).val.obj (op U) :=
  (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (SheafOfModules.unit (O.over U))).inv ≫ β.f 0).val.app (op (Over.mk (𝟙 U))))
      (1 : (O.over U).obj.obj (op (Over.mk (𝟙 U))))

/-- The section of a morphism of complexes is annihilated by the differential. -/
theorem cocycleOfOver_d {A : CochainComplex (SheafOfModules.{u} O) ℤ} {U : C}
    (β : unitComplexOver O U ⟶
      ((overFunctor O U).mapHomologicalComplex (ComplexShape.up ℤ)).obj A) :
    (A.d 0 1).val.app (op U) (cocycleOfOver O β) = 0 := by
  have hd : (unitComplexOver O U).d 0 1 = 0 :=
    HomologicalComplex.single_obj_d (V := SheafOfModules.{u} (O.over U))
      (c := ComplexShape.up ℤ) 0 (SheafOfModules.unit (O.over U)) 0 1
  have h1 : β.f 0 ≫ (((overFunctor O U).mapHomologicalComplex (ComplexShape.up ℤ)).obj A).d 0 1
      = 0 := (β.comm 0 1).trans (by rw [hd, zero_comp])
  have h2 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (SheafOfModules.unit (O.over U))).inv ≫ β.f 0 ≫
        (((overFunctor O U).mapHomologicalComplex (ComplexShape.up ℤ)).obj A).d 0 1 = 0 :=
    (congrArg (fun φ => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (SheafOfModules.unit (O.over U))).inv ≫ φ) h1).trans comp_zero
  exact (congrArg (fun φ => φ.val.app (op (Over.mk (𝟙 U)))
    (1 : (O.over U).obj.obj (op (Over.mk (𝟙 U))))) h2).trans rfl

/-- The section of the morphism of complexes of `s` is `s`. -/
theorem cocycleOfOver_cocycleHomOver (A : CochainComplex (SheafOfModules.{u} O) ℤ) (U : C)
    (s : (A.X 0).val.obj (op U)) (hs : (A.d 0 1).val.app (op U) s = 0) :
    cocycleOfOver O (cocycleHomOver O A U s hs) = s := by
  rw [cocycleOfOver, cocycleHomOver_f, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact unitHomOver_val_app_id O (A.X 0) U s

/-- A morphism of complexes `O|_U[0] ⟶ A|_U` is that of its section. -/
theorem eq_cocycleHomOver {A : CochainComplex (SheafOfModules.{u} O) ℤ} {U : C}
    (β : unitComplexOver O U ⟶
      ((overFunctor O U).mapHomologicalComplex (ComplexShape.up ℤ)).obj A) :
    β = cocycleHomOver O A U (cocycleOfOver O β) (cocycleOfOver_d O β) := by
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [cocycleHomOver_f]
  refine (Iso.inv_comp_eq _).1 (unitHom_ext_over O ?_)
  exact (unitHomOver_val_app_id ..).symm

/-- The section `cocycleOfOver` is natural in the complex. -/
theorem cocycleOfOver_comp {A B : CochainComplex (SheafOfModules.{u} O) ℤ} {U : C}
    (β : unitComplexOver O U ⟶
      ((overFunctor O U).mapHomologicalComplex (ComplexShape.up ℤ)).obj A) (g : A ⟶ B) :
    cocycleOfOver O
        (β ≫ ((overFunctor O U).mapHomologicalComplex (ComplexShape.up ℤ)).map g) =
      (g.f 0).val.app (op U) (cocycleOfOver O β) := by
  have e : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (SheafOfModules.unit (O.over U))).inv ≫
          (β ≫ ((overFunctor O U).mapHomologicalComplex (ComplexShape.up ℤ)).map g).f 0 =
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (SheafOfModules.unit (O.over U))).inv ≫ β.f 0) ≫ (overFunctor O U).map (g.f 0) :=
    (Category.assoc _ _ _).symm
  exact (congrArg (fun φ : SheafOfModules.unit (O.over U) ⟶ (B.X 0).over U =>
    (φ.val.app (op (Over.mk (𝟙 U))))
      (1 : (O.over U).obj.obj (op (Over.mk (𝟙 U))))) e).trans rfl

end SheafOfModules

end
