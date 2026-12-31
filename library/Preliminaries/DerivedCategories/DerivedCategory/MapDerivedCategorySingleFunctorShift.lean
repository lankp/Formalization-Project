/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategorySingleFunctorShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Shift.SingleFunctors

/-!
# An exact functor and the single complexes, with the shift

An exact additive functor `F : C₁ ⥤ C₂` satisfies `F(A[-n]) ≅ (F A)[-n]` in the derived categories
(`CategoryTheory.Functor.mapDerivedCategorySingleFunctor`). These isomorphisms commute with the
shift.

## Main definitions

* `DCAG.MapDerivedCategorySingleShift.precomp`: a family of single functors, composed with a functor
  into its source.
* `DCAG.MapDerivedCategorySingleShift.mapDerivedCategorySingleFunctorsIso`: the isomorphisms
  `F(A[-n]) ≅ (F A)[-n]`, as an isomorphism of families of single functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w₁ w₂ v₁ v₂ v₃ u₁ u₂ u₃

namespace DCAG.MapDerivedCategorySingleShift

section Precomp

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Preadditive D] [HasShift D ℤ]

/-- The family of single functors `F ⋙ S.functor a`, for a family `S` and a functor `F : C₁ ⥤ C₂`.
-/
@[simps functor]
def precomp (F : C₁ ⥤ C₂) (S : SingleFunctors C₂ D ℤ) : SingleFunctors C₁ D ℤ where
  functor a := F ⋙ S.functor a
  shiftIso n a a' ha' :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (S.shiftIso n a a' ha')
  shiftIso_zero a := by
    ext X
    simp [S.shiftIso_zero_hom_app]
  shiftIso_add n m a a' a'' ha' ha'' := by
    ext X
    simp [S.shiftIso_add_hom_app n m a a' a'' ha' ha'']

omit [Preadditive D] in
/-- The shift isomorphisms of `precomp F S` at `X` are those of `S` at `F.obj X`. -/
@[simp]
lemma precomp_shiftIso_hom_app (F : C₁ ⥤ C₂) (S : SingleFunctors C₂ D ℤ) (n a a' : ℤ)
    (ha' : n + a = a') (X : C₁) :
    ((precomp F S).shiftIso n a a' ha').hom.app X = (S.shiftIso n a a' ha').hom.app (F.obj X) := by
  simp [precomp]

end Precomp

section Exact

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An additive functor `F` carries the complex `A[-n]` to `(F A)[-n]`, and these isomorphisms of
complexes commute with the shift. -/
def mapHomologicalComplexSingleFunctorsIso :
    (CochainComplex.singleFunctors C₁).postcomp (F.mapHomologicalComplex (ComplexShape.up ℤ)) ≅
      precomp F (CochainComplex.singleFunctors C₂) :=
  SingleFunctors.isoMk
    (fun a ↦ HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) a)
    (fun n a a' ha' ↦ by
      ext X i
      obtain rfl : a' = a + n := by lia
      by_cases h : i = a
      · subst h
        simp only [CochainComplex.singleFunctors, NatTrans.comp_app, HomologicalComplex.comp_f]
        refine Eq.trans ?_ (congrArg (· ≫ (((precomp F
          (CochainComplex.singleFunctors C₂)).shiftIso n i (i + n) ha').hom.app X).f i)
          (HomologicalComplex.singleMapHomologicalComplex_hom_app_self
            F (ComplexShape.up ℤ) (i + n) X)).symm
        simp only [Functor.comp_obj, CochainComplex.shiftFunctor_obj_X',
          SingleFunctors.postcomp_functor, Functor.mapHomologicalComplex_obj_X,
          SingleFunctors.postcomp_shiftIso_hom_app, NatIso.ofComponents_hom_app,
          HomologicalComplex.comp_f, Functor.mapHomologicalComplex_commShiftIso_inv_app_f,
          Functor.mapHomologicalComplex_map_f, HomologicalComplex.Hom.isoOfComponents_hom_f,
          eqToIso.hom, Category.id_comp,
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
          HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq, eqToIso.inv,
          CochainComplex.singleFunctors, precomp_shiftIso_hom_app]
        rw [eqToHom_map F, eqToHom_map F, eqToHom_map F]
        exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans ((eqToHom_trans _ _).trans
          ((congrArg (· ≫ _) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm)
      · apply IsZero.eq_of_tgt
        exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) a (F.obj X) i h)

variable [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂]

/-- An exact functor `F` carries `A[-n]` in the derived category to `(F A)[-n]`, and these
isomorphisms commute with the shift. -/
def mapDerivedCategorySingleFunctorsIso :
    (DerivedCategory.singleFunctors C₁).postcomp F.mapDerivedCategory ≅
      precomp F (DerivedCategory.singleFunctors C₂) :=
  SingleFunctors.postcompPostcompIso (CochainComplex.singleFunctors C₁) DerivedCategory.Q
      F.mapDerivedCategory ≪≫
    SingleFunctors.postcompIsoOfIso (CochainComplex.singleFunctors C₁)
      F.mapDerivedCategoryFactors ≪≫
    (SingleFunctors.postcompPostcompIso (CochainComplex.singleFunctors C₁)
      (F.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q).symm ≪≫
    (SingleFunctors.postcompFunctor C₁ ℤ DerivedCategory.Q).mapIso
      (mapHomologicalComplexSingleFunctorsIso F) ≪≫
    SingleFunctors.isoMk (fun _ ↦ Functor.associator _ _ _) (fun n a a' ha' ↦ by
      ext X
      simp [precomp, DerivedCategory.singleFunctors])

/-- The components of `mapDerivedCategorySingleFunctorsIso` are the isomorphisms
`Functor.mapDerivedCategorySingleFunctor`. -/
lemma mapDerivedCategorySingleFunctorsIso_hom_hom_app (a : ℤ) (A : C₁) :
    ((mapDerivedCategorySingleFunctorsIso F).hom.hom a).app A =
      (F.mapDerivedCategorySingleFunctor a).hom.app A := by
  simp only [SingleFunctors.postcomp_functor, Functor.comp_obj,
    mapDerivedCategorySingleFunctorsIso, SingleFunctors.postcompFunctor_obj,
    mapHomologicalComplexSingleFunctorsIso, SingleFunctors.isoMk, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, SingleFunctors.comp_hom, SingleFunctors.postcompFunctor_map_hom,
    NatTrans.comp_app, SingleFunctors.postcompPostcompIso_hom_hom_app,
    SingleFunctors.postcompIsoOfIso_hom_hom_app, SingleFunctors.postcompPostcompIso_inv_hom_app,
    Functor.whiskerRight_app, Functor.associator_hom_app, Category.id_comp,
    Functor.mapDerivedCategorySingleFunctor, DerivedCategory.singleFunctorIsoCompQ,
    Functor.isoWhiskerRight_refl, Functor.isoWhiskerLeft_refl, Iso.refl_symm, Iso.refl_trans,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.refl_hom,
    Functor.whiskerLeft_app, Functor.associator_inv_app, DerivedCategory.Q_obj_single_obj,
    NatTrans.id_app, Category.comp_id]
  exact (congrArg (F.mapDerivedCategoryFactors.hom.app _ ≫ ·) (Category.comp_id _)).trans
    (Category.id_comp _).symm

end Exact

end DCAG.MapDerivedCategorySingleShift

end
