/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/DerivedGlobalSectionsOfModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.DerivedCategories.DerivedCategory.KInjectiveRepresentative

/-!
# Derived sections of sheaves of modules on a ringed site

Let `(C, O)` be a ringed site. The functors of global sections and of sections over an object `U`,
on sheaves of `O`-modules and with values in abelian groups, have unbounded right derived functors
`RΓ(C, -)` and `RΓ(U, -)`. On a K-injective complex `I` they are computed by the complexes of
sections `Γ(C, I)` and `Γ(U, I)`, naturally in `I`.

## Main definitions

* `DCAG.Cohomology.ModuleSections.moduleGlobalSections`: the functor of global sections.
* `DCAG.Cohomology.ModuleSections.derivedModuleGlobalSections`: its unbounded right derived functor.
* `DCAG.Cohomology.ModuleSections.globalSectionsKInjectiveIso`: the isomorphism `Γ(C, I) ≅ RΓ(C, I)`
  for a K-injective complex.
* `DCAG.Cohomology.ModuleSections.sectionsKInjectiveIso`: the isomorphism `Γ(U, I) ≅ RΓ(U, I)` for a
  K-injective complex.

## Main results

* `DCAG.Cohomology.ModuleSections.rightDerivedObjIso_naturality`: for every additive functor `F`,
  the isomorphism `F(I) ≅ RF(I)` is natural in the K-injective complex `I`.
* `DCAG.Cohomology.ModuleSections.globalSectionsKInjectiveIso_naturality`: the case of global
  sections.

## References

* [Stacks Project, Tag 0D6I](https://stacks.math.columbia.edu/tag/0D6I)
* [Stacks Project, Tag 07A5](https://stacks.math.columbia.edu/tag/07A5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace DCAG.Cohomology.ModuleSections

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Let `RF` be a right derived functor of an additive functor `F`. The isomorphism `F(I) ≅ RF(I)`
is natural in the K-injective complex `I`. -/
theorem rightDerivedObjIso_naturality
    {A : Type (u + 1)} [Category.{u} A] [Abelian A] [HasDerivedCategory.{u + 1} A]
    {B : Type (u + 1)} [Category.{u} B] [Abelian B] [HasDerivedCategory.{u + 1} B]
    (hres : ∀ K : CochainComplex A ℤ,
      ∃ (J : CochainComplex A ℤ) (i : K ⟶ J), J.IsKInjective ∧ QuasiIso i)
    (F : A ⥤ B) (hF : F.Additive) (RF : DerivedCategory A ⥤ DerivedCategory B)
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    (hRF : RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    {I J : CochainComplex A ℤ} [hI : I.IsKInjective] [hJ : J.IsKInjective] (t : I ⟶ J) :
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map t) ≫
        (rightDerivedObjIso hres F hF RF α hRF J hJ).hom =
      (rightDerivedObjIso hres F hF RF α hRF I hI).hom ≫ RF.map (DerivedCategory.Q.map t) := by
  have h₁ := (DerivedCategory.quotientCompQhIso B).inv.naturality
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map t)
  have h₂ := congrArg DerivedCategory.Qh.map
    ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.naturality t)
  have h₃ := α.naturality ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map t)
  have h₄ := congrArg RF.map ((DerivedCategory.quotientCompQhIso A).hom.naturality t)
  simp only [Functor.comp_map, Functor.map_comp] at h₁ h₂ h₃ h₄
  simp only [rightDerivedObjIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    asIso_hom, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]

variable (X : RingedSite.{u, u, u})

/-- The functor of global sections of sheaves of modules on a ringed site, with values in abelian
groups. -/
noncomputable abbrev moduleGlobalSections :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.toSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⋙
    RingedSite.abelianGlobalSectionsFunctor X

/-- The functor of sections over `U` of sheaves of modules is that of sheaves of abelian groups
after the forgetful functor. -/
theorem sectionsOverObject_eq_toSheaf_comp_sheafSections (U : X.C) :
    Localization.sectionsOverObject X U =
      SheafOfModules.toSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⋙
        (sheafSections X.J AddCommGrpCat.{u}).obj (op U) :=
  rfl

/-- The functor of global sections on the homotopy category, with values in the derived category of
abelian groups. -/
noncomputable abbrev homotopyModuleGlobalSections :
    HomotopyCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (ComplexShape.up ℤ) ⥤
      DerivedCategory AddCommGrpCat.{u} :=
  (moduleGlobalSections X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The unbounded right derived functor `RΓ(C, -)` of the global sections of sheaves of modules on a
ringed site. -/
noncomputable abbrev derivedModuleGlobalSections :
    DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ⥤
      DerivedCategory AddCommGrpCat.{u} :=
  (homotopyModuleGlobalSections X).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ))

/-- The morphism `Γ(C, K) ⟶ RΓ(C, K)`, natural in the complex `K`. -/
noncomputable abbrev derivedModuleGlobalSectionsUnit :
    homotopyModuleGlobalSections X ⟶
      DerivedCategory.Qh ⋙ derivedModuleGlobalSections X :=
  (homotopyModuleGlobalSections X).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ))

/-- The morphism `Γ(U, K) ⟶ RΓ(U, K)`, natural in the complex `K`. -/
noncomputable abbrev derivedSectionsOverObjectUnit (U : X.C) :
    Localization.homotopySectionsOverObject X U ⟶
      DerivedCategory.Qh ⋙ Localization.derivedSectionsOverObject X U :=
  (Localization.homotopySectionsOverObject X U).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ))

/-- The isomorphism `Γ(C, I) ≅ RΓ(C, I)` for a K-injective complex `I` of sheaves of modules. -/
noncomputable def globalSectionsKInjectiveIso
    (I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [I.IsKInjective] :
    DerivedCategory.Q.obj (RingedSite.globalSectionsComplex X I) ≅
      (derivedModuleGlobalSections X).obj (DerivedCategory.Q.obj I) :=
  rightDerivedObjIso Localization.enoughKInjectives (moduleGlobalSections X) inferInstance
    (derivedModuleGlobalSections X) (derivedModuleGlobalSectionsUnit X) inferInstance I
    inferInstance

/-- The isomorphism `Γ(U, I) ≅ RΓ(U, I)` for a K-injective complex `I` of sheaves of modules. -/
noncomputable def sectionsKInjectiveIso (U : X.C)
    (I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [I.IsKInjective] :
    DerivedCategory.Q.obj (RingedSite.sectionComplex X I U) ≅
      (Localization.derivedSectionsOverObject X U).obj (DerivedCategory.Q.obj I) :=
  rightDerivedObjIso Localization.enoughKInjectives (Localization.sectionsOverObject X U)
    inferInstance (Localization.derivedSectionsOverObject X U) (derivedSectionsOverObjectUnit X U)
    inferInstance I inferInstance

/-- For a morphism `t : I ⟶ J` of K-injective complexes of sheaves of modules, the isomorphisms
`Γ(C, I) ≅ RΓ(C, I)` and `Γ(C, J) ≅ RΓ(C, J)` are compatible with `t`. -/
theorem globalSectionsKInjectiveIso_naturality
    {I J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [I.IsKInjective] [J.IsKInjective]
    (t : I ⟶ J) :
    DerivedCategory.Q.map
          (((moduleGlobalSections X).mapHomologicalComplex (ComplexShape.up ℤ)).map t) ≫
        (globalSectionsKInjectiveIso X J).hom =
      (globalSectionsKInjectiveIso X I).hom ≫
        (derivedModuleGlobalSections X).map (DerivedCategory.Q.map t) :=
  rightDerivedObjIso_naturality _ _ _ _ _ _ t

end DCAG.Cohomology.ModuleSections

end
