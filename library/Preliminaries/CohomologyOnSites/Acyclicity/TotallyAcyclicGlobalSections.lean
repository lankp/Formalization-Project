/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Acyclicity/TotallyAcyclicAnySite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on global sections;
docstrings.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.CohomologyOnSites.Acyclicity.PushforwardOfAnInjective
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# Totally acyclic sheaves of modules and global sections

The global sections of a sheaf of modules `M` over a sheaf of rings `R` are the morphisms `R ⟶ M`,
and also the morphisms from the free abelian sheaf on one element to `M`. So the higher right
derived functors of the global sections are zero on `M` if the abelian sheaf of `M` is totally
acyclic.

## Main results

* `DCAG.Cohomology.isZero_rightDerived_globalSectionsFunctor_of_isTotallyAcyclic`: this statement.

## References

* [Stacks Project, Tag 0731](https://stacks.math.columbia.edu/tag/0731)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite

universe u u'

namespace DCAG.Cohomology

-- There is a second instance `Abelian (SheafOfModules R)`, at other universes.
attribute [local instance 5000] SheafOfModules.instAbelian

variable {C : Type u'} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J RingCat.{u})

/-- The constant sheaf of sets with one element. -/
abbrev finalSheaf : Sheaf J (Type u) :=
  ⟨(Functor.const Cᵒᵖ).obj PUnit.{u + 1}, Presheaf.isSheaf_of_isTerminal J Types.isTerminalPUnit⟩

/-- The morphisms from `R` to `M` are the morphisms from the free abelian sheaf on one element to
the abelian sheaf of `M`: both are the global sections of `M`. -/
def unitHomEquivFreeFinal (M : SheafOfModules.{u} R) :
    (SheafOfModules.unit R ⟶ M) ≃
      ((Presheaf.freeAbelianSheaf J).obj (finalSheaf J).obj ⟶ (SheafOfModules.toSheaf R).obj M) :=
  M.unitHomEquiv.trans ((Functor.sectionsEquivHom ((sheafToPresheaf J AddCommGrpCat.{u} ⋙
      Presheaf.forgetAbelian).obj ((SheafOfModules.toSheaf R).obj M)) PUnit).trans
    ((Presheaf.freeAbelianSheafAdj J).homEquiv (finalSheaf J).obj
      ((SheafOfModules.toSheaf R).obj M)).symm)

omit [J.WEqualsLocallyBijective AddCommGrpCat] in
/-- The bijection `unitHomEquivFreeFinal` on a morphism. -/
lemma unitHomEquivFreeFinal_apply (M : SheafOfModules.{u} R) (a : SheafOfModules.unit R ⟶ M) :
    unitHomEquivFreeFinal J R M a =
      ((Presheaf.freeAbelianSheafAdj J).homEquiv (finalSheaf J).obj
        ((SheafOfModules.toSheaf R).obj M)).symm
        (Functor.sectionsEquivHom ((sheafToPresheaf J AddCommGrpCat.{u} ⋙
          Presheaf.forgetAbelian).obj ((SheafOfModules.toSheaf R).obj M)) PUnit
          (M.unitHomEquiv a)) := rfl

omit [J.WEqualsLocallyBijective AddCommGrpCat] in
/-- The bijection `unitHomEquivFreeFinal` is natural. -/
lemma unitHomEquivFreeFinal_comp {M N : SheafOfModules.{u} R}
    (a : SheafOfModules.unit R ⟶ M) (p : M ⟶ N) :
    unitHomEquivFreeFinal J R N (a ≫ p) =
      unitHomEquivFreeFinal J R M a ≫ (SheafOfModules.toSheaf R).map p := by
  rw [unitHomEquivFreeFinal_apply, unitHomEquivFreeFinal_apply,
    ← Adjunction.homEquiv_naturality_right_symm]
  rfl

omit [J.WEqualsLocallyBijective AddCommGrpCat] in
/-- The bijection `unitHomEquivFreeFinal` is additive. -/
lemma unitHomEquivFreeFinal_add (M : SheafOfModules.{u} R) (a b : SheafOfModules.unit R ⟶ M) :
    unitHomEquivFreeFinal J R M (a + b) =
      unitHomEquivFreeFinal J R M a + unitHomEquivFreeFinal J R M b := by
  have h : ∀ c : SheafOfModules.unit R ⟶ M, unitHomEquivFreeFinal J R M c =
      unitHomEquivFreeFinal J R _ (𝟙 _) ≫ (SheafOfModules.toSheaf R).map c := fun c => by
    rw [← unitHomEquivFreeFinal_comp, Category.id_comp]
  rw [h (a + b), h a, h b, Functor.map_add, Preadditive.comp_add]

/-- The functors `Hom(R, -)` and `Hom(ℤ, -)` on sheaves of `R`-modules are isomorphic, where `ℤ` is
the free abelian sheaf on one element. -/
def unitCoyonedaIsoFreeAbelianSheaf :
    preadditiveCoyoneda.obj (op (SheafOfModules.unit R)) ≅
      SheafOfModules.toSheaf R ⋙
        preadditiveCoyoneda.obj (op ((Presheaf.freeAbelianSheaf J).obj (finalSheaf J).obj)) :=
  NatIso.ofComponents
    (fun M => (AddEquiv.mk' (unitHomEquivFreeFinal J R M)
      (unitHomEquivFreeFinal_add J R M)).toAddCommGrpIso)
    (fun {M N} p => by
      ext a
      exact unitHomEquivFreeFinal_comp J R a p)

variable [HasExt.{max u' u} (Sheaf J AddCommGrpCat.{u})] [EnoughInjectives (Sheaf J
    AddCommGrpCat.{u})]
  [EnoughInjectives (SheafOfModules.{u} R)] [HasExt.{max u' u} (SheafOfModules.{u} R)]

/-- The group `Extⁿ(R, M)` of sheaves of modules is zero if the group `Extⁿ(ℤ, M)` of abelian
sheaves is. -/
lemma subsingleton_ext_unit (M : SheafOfModules.{u} R) (n : ℕ)
    (hM : Subsingleton (Ext.{max u' u} ((Presheaf.freeAbelianSheaf J).obj (finalSheaf J).obj)
      ((SheafOfModules.toSheaf R).obj M) n)) :
    Subsingleton (Ext.{max u' u} (SheafOfModules.unit R) M n) := by
  have : PreservesFiniteColimits (SheafOfModules.toSheaf.{u} R) :=
    ModuleSheafCohomology.Univ.toSheaf_preservesFiniteColimits J R
  have htf : ∀ U, Module.IsTorsionFree ℤ
      (((Presheaf.freeAbelianSheaf J).obj (finalSheaf J).obj).obj.obj U) :=
    ModuleSheafCohomology.isTorsionFree_sheafify J _ (fun V => by
      change Module.IsTorsionFree ℤ (FreeAbelianGroup PUnit)
      exact Module.Flat.isTorsionFree)
  let c := (ModuleSheafCohomology.extComparisonIso (SheafOfModules.toSheaf R)
    ((Presheaf.freeAbelianSheaf J).obj (finalSheaf J).obj) (SheafOfModules.unit R)
    (fun I _ m e => ext_eq_zero_of_isTorsionFree_largeSite.{u} J R I _ htf m e)
    (unitCoyonedaIsoFreeAbelianSheaf J R) n).app M
  exact c.addCommGroupIsoToAddEquiv.subsingleton_congr.mpr hM

/-- **Tag 0731 (3).** The higher right derived functors of the global sections are zero on a sheaf
of modules with totally acyclic abelian sheaf. -/
theorem isZero_rightDerived_globalSectionsFunctor_of_isTotallyAcyclic (M : SheafOfModules.{u} R)
    (hM : IsTotallyAcyclic J ((SheafOfModules.toSheaf R).obj M)) (n : ℕ) (hn : 0 < n) :
    IsZero (((SiteModules.globalSectionsFunctor.{u', u, u, u} R).rightDerived n).obj M) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  let I := injectiveResolution M
  let E := SiteModules.globalSectionsFunctor.{u', u, u, u} R
  let K := (E.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  have hExt : Subsingleton (Ext.{max u' u} (SheafOfModules.unit R) M (n + 1)) :=
    subsingleton_ext_unit J R M (n + 1) (hM (finalSheaf J) (n + 1) (by lia))
  have hex : K.ExactAt (n + 1) := by
    rw [HomologicalComplex.exactAt_iff' K n (n + 1) (n + 2) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    let a := (I.cocomplex.X (n + 1)).unitHomEquiv.symm x
    have hax : (I.cocomplex.X (n + 1)).unitHomEquiv a = x :=
      (I.cocomplex.X (n + 1)).unitHomEquiv.apply_symm_apply x
    have ha : a ≫ I.cocomplex.d (n + 1) (n + 2) = 0 := by
      apply (I.cocomplex.X (n + 2)).unitHomEquiv.injective
      rw [SheafOfModules.unitHomEquiv_comp_apply, hax]
      exact hx.trans (Subtype.ext (funext fun X => rfl))
    have he : I.extMk a (n + 2) rfl ha = 0 := Subsingleton.elim _ _
    obtain ⟨b, hb⟩ := (I.extMk_eq_zero_iff a (n + 2) rfl ha n rfl).mp he
    refine ⟨(I.cocomplex.X n).unitHomEquiv b, ?_⟩
    change SheafOfModules.sectionsMap (I.cocomplex.d n (n + 1)) _ = x
    rw [← SheafOfModules.unitHomEquiv_comp_apply, hb, hax]
  exact hex.isZero_homology.of_iso (I.isoRightDerivedObj E (n + 1))

end DCAG.Cohomology

end
