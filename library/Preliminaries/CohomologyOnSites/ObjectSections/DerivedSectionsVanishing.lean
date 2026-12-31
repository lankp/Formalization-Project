/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ObjectSections/DerivedSectionsVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Preliminaries.ModulesOnSites.Sheaf.ToSheafColimits
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef

/-!
# Vanishing of derived sections of a sheaf of modules over an object

Let `(C, J)` be a site whose objects may lie in a larger universe than its morphisms, `R` a sheaf of
rings on it, `F` a sheaf of `R`-modules and `U` an object of `C`. If the cohomology over `U` of the
sheaf of abelian groups underlying `F` vanishes in a degree `n > 0`, then the `n`-th right derived
functor of the sections over `U`, on sheaves of `R`-modules, vanishes on `F`.

## Main results

* `DCAG.Cohomology.ObjectSections.subsingleton_rightDerived_evaluation`: this statement.

## References

* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Abelian ModuleSheafCohomology

universe v u u'

namespace CategoryTheory.SheafOfModules

/-- The functor of sections over an object, on sheaves of modules, is additive. -/
instance evaluation_additive {C : Type u'} [Category.{u} C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{v}) (U : Cᵒᵖ) :
    (SheafOfModules.evaluation R U).Additive where
  map_add := rfl

end CategoryTheory.SheafOfModules

namespace DCAG.Cohomology.ObjectSections

section Corepresentation

variable {C : Type u'} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u}] [J.WEqualsLocallyBijective Ab.{u}]

/-- The sheaf of modules associated to `R ⊗ ℤ[Hom(-, U)]`. It represents the sections over `U`. -/
abbrev sectionObject (R : Sheaf J RingCat.{u}) (U : C) : SheafOfModules.{u} R :=
  (PresheafOfModules.sheafification (𝟙 R.obj)).obj
    (PresheafOfModules.tensorPresheaf.{u} R.obj (yoneda.obj U ⋙ AddCommGrpCat.free))

/-- Morphisms from `sectionObject` to `M` are the sections of `M` over `U`. -/
private def sectionHomAddEquiv (R : Sheaf J RingCat.{u}) (U : C) (M : SheafOfModules.{u} R) :
    (sectionObject J R U ⟶ M) ≃+ M.val.obj (op U) :=
  (Iso.addCommGroupIsoToAddEquiv ((tensorSheafHomIso.{u} J R
    (yoneda.obj U ⋙ AddCommGrpCat.free)).app M)).trans
      (((sheafificationAdjunction J Ab.{u}).homAddEquiv
        (yoneda.obj U ⋙ AddCommGrpCat.free) ((SheafOfModules.toSheaf R).obj M)).trans
          (freeEvaluationHomAddEquiv U M.val.presheaf))

/-- The isomorphism `sectionHomAddEquiv` is natural in the sheaf of modules. -/
private lemma sectionHomAddEquiv_comp (R : Sheaf J RingCat.{u}) (U : C)
    {M N : SheafOfModules.{u} R} (a : sectionObject J R U ⟶ M) (f : M ⟶ N) :
    sectionHomAddEquiv J R U N (a ≫ f) =
      f.val.app (op U) (sectionHomAddEquiv J R U M a) := by
  have h := ConcreteCategory.congr_hom
    ((tensorSheafHomIso.{u} J R (yoneda.obj U ⋙ AddCommGrpCat.free)).hom.naturality f) a
  change freeEvaluationHomAddEquiv U N.val.presheaf
      ((sheafificationAdjunction J Ab.{u}).homEquiv _ _
        (((tensorSheafHomIso.{u} J R (yoneda.obj U ⋙ AddCommGrpCat.free)).hom.app N) (a ≫ f))) =
    f.val.app (op U) (freeEvaluationHomAddEquiv U M.val.presheaf
      ((sheafificationAdjunction J Ab.{u}).homEquiv _ _
        (((tensorSheafHomIso.{u} J R (yoneda.obj U ⋙ AddCommGrpCat.free)).hom.app M) a)))
  rw [show ((tensorSheafHomIso.{u} J R (yoneda.obj U ⋙ AddCommGrpCat.free)).hom.app N)
      (a ≫ f) = ((tensorSheafHomIso.{u} J R (yoneda.obj U ⋙ AddCommGrpCat.free)).hom.app M) a ≫
      (SheafOfModules.toSheaf R).map f from h]
  exact congrArg (freeEvaluationHomAddEquiv U N.val.presheaf)
    ((sheafificationAdjunction J Ab.{u}).homEquiv_naturality_right
      (((tensorSheafHomIso.{u} J R (yoneda.obj U ⋙ AddCommGrpCat.free)).hom.app M) a)
      ((SheafOfModules.toSheaf R).map f))

end Corepresentation

section Comparison

variable {C : Type u'} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u}] [J.WEqualsLocallyBijective Ab.{u}]
  [HasExt.{max u' u} (Sheaf J Ab.{u})] [EnoughInjectives (Sheaf J Ab.{u})]

/-- If the cohomology over `U` in degree `n` of the sheaf of abelian groups underlying `F` vanishes,
then `Ext^n` from `sectionObject` to `F` vanishes. -/
private lemma sectionObject_ext_subsingleton (R : Sheaf J RingCat.{u})
    [EnoughInjectives (SheafOfModules.{u} R)] [HasExt.{max u' u} (SheafOfModules.{u} R)]
    (F : SheafOfModules.{u} R) (U : C) (n : ℕ)
    (hF : IsZero (Sheaf.H'.{max u' u} ((SheafOfModules.toSheaf R).obj F) n U)) :
    Subsingleton (Ext.{max u' u} (sectionObject J R U) F n) := by
  have : PreservesFiniteColimits (SheafOfModules.toSheaf.{u} R) :=
    ⟨fun _ _ _ ↦ SheafOfModules.preservesColimitsOfShape_toSheaf R⟩
  let P := yoneda.obj U ⋙ AddCommGrpCat.free
  let X := (presheafToSheaf J Ab.{u}).obj P
  let G := preadditiveCoyoneda.obj (op X)
  let β := tensorSheafHomIso.{u} J R P
  have h : ∀ (I : SheafOfModules.{u} R) [Injective I] (m : ℕ)
      (e : Ext.{max u' u} X ((SheafOfModules.toSheaf R).obj I) (m + 1)), e = 0 :=
    fun I _ m e ↦ ext_eq_zero_of_isTorsionFree.{u} J R I _
      (isTorsionFree_sheafify_free J (yoneda.obj U)) m e
  let c : extFunctorObj (sectionObject J R U) n ≅
      SheafOfModules.toSheaf R ⋙ extFunctorObj X n :=
    extFunctorObjIsoRightDerived _ (sectionObject J R U)
        (compCorepresentation (SheafOfModules.toSheaf R) G X
          (Iso.refl _) (sectionObject J R U) β) n ≪≫
      comparisonIso (SheafOfModules.toSheaf R) G X (Iso.refl _)
          (sectionObject J R U) β h n ≪≫
        Functor.isoWhiskerLeft (SheafOfModules.toSheaf R)
          (extFunctorObjIsoRightDerived G X (Iso.refl _) n).symm
  have hsub : Subsingleton (Ext.{max u' u} X ((SheafOfModules.toSheaf R).obj F) n) :=
    AddCommGrpCat.isZero_iff_subsingleton.mp hF
  exact ⟨fun x y ↦
    (ConcreteCategory.bijective_of_isIso (c.app F).hom).injective (hsub.elim _ _)⟩

end Comparison

/-- If the cohomology over `U` in degree `n + 1` of the sheaf of abelian groups underlying `F`
vanishes, then the `(n + 1)`-st right derived functor of the sections over `U` vanishes on `F`. -/
theorem subsingleton_rightDerived_evaluation {C : Type u'} [Category.{u} C]
    (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u})
    [HasSheafify J Ab.{u}] [J.WEqualsLocallyBijective Ab.{u}]
    [HasExt.{max u' u} (Sheaf J Ab.{u})] [EnoughInjectives (Sheaf J Ab.{u})]
    [EnoughInjectives (SheafOfModules.{u} R)] [HasExt.{max u' u} (SheafOfModules.{u} R)]
    (F : SheafOfModules.{u} R) (U : C) (n : ℕ)
    (hF : IsZero (Sheaf.H'.{max u' u} ((SheafOfModules.toSheaf R).obj F) (n + 1) U)) :
    Subsingleton (((SheafOfModules.evaluation R (op U)).rightDerived (n + 1)).obj F) := by
  let I := injectiveResolution F
  let E := SheafOfModules.evaluation R (op U)
  let K := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  have hex : K.ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff' K n (n + 1) (n + 2) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    let a := (sectionHomAddEquiv J R U (I.cocomplex.X (n + 1))).symm x
    have hax : sectionHomAddEquiv J R U (I.cocomplex.X (n + 1)) a = x :=
      (sectionHomAddEquiv J R U (I.cocomplex.X (n + 1))).apply_symm_apply x
    have ha : a ≫ I.cocomplex.d (n + 1) (n + 2) = 0 := by
      apply (sectionHomAddEquiv J R U (I.cocomplex.X (n + 2))).injective
      rwa [sectionHomAddEquiv_comp, map_zero, hax]
    have he : I.extMk a (n + 2) rfl ha = 0 :=
      (sectionObject_ext_subsingleton J R F U (n + 1) hF).elim _ _
    obtain ⟨b, hb⟩ := (I.extMk_eq_zero_iff a (n + 2) rfl ha n rfl).mp he
    refine ⟨sectionHomAddEquiv J R U (I.cocomplex.X n) b, ?_⟩
    change (I.cocomplex.d n (n + 1)).val.app (op U) _ = x
    rw [← sectionHomAddEquiv_comp, hb, hax]
  exact ModuleCat.isZero_iff_subsingleton.mp
    (hex.isZero_homology.of_iso (I.isoRightDerivedObj E (n + 1)))

end DCAG.Cohomology.ObjectSections

end
