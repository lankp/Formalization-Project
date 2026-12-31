/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/GlobalDerivedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
import Preliminaries.Tags.StacksAttribute

/-!
# The derived Hom complex on a ringed site

Let `(C, O)` be a ringed site and `K`, `L ∈ D(O)`. The derived Hom complex is
`RHom(K, L) = RΓ(C, RSheafHom(K, L))`, an object of `D(Γ(C, O))`. For complexes `F` and `G` there is
a canonical morphism `Hom(F, G) ⟶ RHom(F, G)` in the derived category of abelian groups.

## Main definitions

* `AlgebraicGeometry.RingedSite.globalDerivedHomModules`: the functor `RHom` with values in
  `D(Γ(C, O))`.
* `AlgebraicGeometry.RingedSite.globalDerivedHom`: the functor `RHom` with values in the derived
  category of abelian groups.
* `AlgebraicGeometry.RingedSite.derivedGlobalSectionsModules`: the functor
  `RΓ(C, -) : D(O) ⥤ D(Γ(C, O))`.
* `AlgebraicGeometry.RingedSite.globalSectionsDerivedUnit`: the morphism `Γ(C, H) ⟶ RΓ(C, H)`.
* `AlgebraicGeometry.RingedSite.sheafHomComplexUnit`: the morphism
  `SheafHom(F, G) ⟶ RSheafHom(F, G)`.
* `AlgebraicGeometry.RingedSite.homComplexToGlobalDerivedHom`: the morphism
  `Hom(F, G) ⟶ RHom(F, G)`.
* `AlgebraicGeometry.RingedSite.derivedGlobalSectionsModulesForget`,
  `AlgebraicGeometry.RingedSite.globalDerivedHomForget`: the two versions of `RΓ(C, -)` and of
  `RHom` agree.

## References

* [Stacks Project, Tag 0B6E](https://stacks.math.columbia.edu/tag/0B6E)
* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 0D6I](https://stacks.math.columbia.edu/tag/0D6I)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections
open DCAG.Cohomology.SiteModules
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})

/-- The functor `(K, L) ↦ RHom(K, L) = RΓ(C, RSheafHom(K, L))` with values in the derived category
of abelian groups. -/
def globalDerivedHom :
    (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))ᵒᵖ ⥤
      DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) ⥤
        DerivedCategory AddCommGrpCat.{u} :=
  derivedSheafHomBifunctor X ⋙
    (Functor.whiskeringRight _ _ _).obj (derivedModuleGlobalSections X)

/-! ### The canonical map from the Hom complex -/

/-- A complex of abelian groups is isomorphic to its universe lift to the same universe. -/
def uliftComplexSelfIso (D : CochainComplex AddCommGrpCat.{u} ℤ) :
    (AddCommGrpCat.uliftFunctor.{u}.mapHomologicalComplex (ComplexShape.up ℤ)).obj D ≅ D :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ addEquivIsoAddCommGroupIso.hom (AddEquiv.ulift (α := D.X n))) (by
      intro i j _
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro x
      rfl)

/-- The morphism `Γ(C, H) ⟶ RΓ(C, H)` for a complex `H`. -/
def globalSectionsDerivedUnit
    (H : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    DerivedCategory.Q.obj (globalSectionsComplex X H) ⟶
      (derivedModuleGlobalSections X).obj (DerivedCategory.Q.obj H) :=
  ((DerivedCategory.quotientCompQhIso AddCommGrpCat.{u}).app
      (globalSectionsComplex X H)).inv ≫
    DerivedCategory.Qh.map
        (((moduleGlobalSections X).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app H).inv ≫
      (derivedModuleGlobalSectionsUnit X).app
          ((HomotopyCategory.quotient
              (SheafOfModules.{u} (ringSheaf X.O))
            (ComplexShape.up ℤ)).obj H) ≫
        (derivedModuleGlobalSections X).map
          ((DerivedCategory.quotientCompQhIso
            (SheafOfModules.{u} (ringSheaf X.O))).app H).hom

/-- The morphisms `Γ(C, H) ⟶ RΓ(C, H)` as a natural transformation. -/
def globalSectionsDerivedUnitNatTrans :
    (moduleGlobalSections X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ derivedModuleGlobalSections X :=
  Functor.whiskerLeft ((moduleGlobalSections X).mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.quotientCompQhIso AddCommGrpCat.{u}).inv ≫
    Functor.whiskerRight
        (((moduleGlobalSections X).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv)
        DerivedCategory.Qh ≫
      Functor.whiskerLeft
          (HomotopyCategory.quotient
            (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ))
          (derivedModuleGlobalSectionsUnit X) ≫
        Functor.whiskerRight
          (DerivedCategory.quotientCompQhIso
            (SheafOfModules.{u} (ringSheaf X.O))).hom
          (derivedModuleGlobalSections X)

/-- The components of `globalSectionsDerivedUnitNatTrans` are the `globalSectionsDerivedUnit`. -/
theorem globalSectionsDerivedUnitNatTrans_app
    (H : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    (globalSectionsDerivedUnitNatTrans X).app H = globalSectionsDerivedUnit X H := rfl

/-- The morphism `Γ(C, H) ⟶ RΓ(C, H)` is natural in the complex `H`. -/
theorem globalSectionsDerivedUnit_naturality
    {H H' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (φ : H ⟶ H') :
    DerivedCategory.Q.map (globalSectionsComplexMap X φ) ≫ globalSectionsDerivedUnit X H' =
      globalSectionsDerivedUnit X H ≫
        (derivedModuleGlobalSections X).map (DerivedCategory.Q.map φ) :=
  (globalSectionsDerivedUnitNatTrans X).naturality φ

/-- The morphism `SheafHom(F, G) ⟶ RSheafHom(F, G)` for complexes `F` and `G`. -/
def sheafHomComplexUnit
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    DerivedCategory.Q.obj (sheafHomComplex X F G).obj ⟶
      ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj F))).obj
        (DerivedCategory.Q.obj G) :=
  DerivedCategory.Q.map (homMap X (𝟙 F) ((kInjectiveAugmentation X).app G)) ≫
    (derivedSheafHomResolutionComparison X F G).inv

/-- For `G` K-injective the morphism `SheafHom(F, G) ⟶ RSheafHom(F, G)` is the inverse of
`derivedSheafHomComparison`. -/
theorem sheafHomComplexUnit_eq_derivedSheafHomComparison_inv
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [G.IsKInjective] :
    sheafHomComplexUnit X F G = (derivedSheafHomComparison X F G).inv := rfl

/-- The morphism `Hom(F, G) ⟶ RHom(F, G)` for complexes `F` and `G`. -/
def homComplexToGlobalDerivedHom
    (F G : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    DerivedCategory.Q.obj (F.HomComplex G) ⟶
      ((globalDerivedHom X).obj (op (DerivedCategory.Q.obj F))).obj
        (DerivedCategory.Q.obj G) :=
  DerivedCategory.Q.map ((uliftComplexSelfIso (F.HomComplex G)).inv ≫
      (sheafHomComplex X F G).globalSectionsIso.inv) ≫
    globalSectionsDerivedUnit X (sheafHomComplex X F G).obj ≫
      (derivedModuleGlobalSections X).map (sheafHomComplexUnit X F G)

/-! ### Derived global sections valued in modules over the ring of global sections -/

/-- The functor `Γ(C, -)` from `O`-modules to `Γ(C, O)`-modules. -/
abbrev globalSectionsModules :
    SheafOfModules.{u} (ringSheaf X.O) ⥤
      ModuleCat.{u} (GlobalSectionRing (ringSheaf X.O)) :=
  globalSectionsFunctor (ringSheaf X.O)

/-- The abelian group of `globalSectionsModules` is `moduleGlobalSections`. -/
theorem globalSectionsModules_comp_forget₂ :
    globalSectionsModules X ⋙
        forget₂ (ModuleCat.{u} (GlobalSectionRing (ringSheaf X.O)))
          AddCommGrpCat.{u} =
      moduleGlobalSections X :=
  rfl

/-- The functor `Γ(C, -)` from `K(O)` to `D(Γ(C, O))`. -/
abbrev homotopyGlobalSectionsModules :
    HomotopyCategory (SheafOfModules.{u} (ringSheaf X.O))
        (ComplexShape.up ℤ) ⥤
      DerivedCategory
        (ModuleCat.{u} (GlobalSectionRing (ringSheaf X.O))) :=
  haveI : (globalSectionsModules X).Additive :=
    globalSectionsFunctor_additive.{u, u, u, u} (ringSheaf X.O)
  (globalSectionsModules X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The functor `RΓ(C, -) : D(O) ⥤ D(Γ(C, O))`. -/
abbrev derivedGlobalSectionsModules :
    DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) ⥤
      DerivedCategory
        (ModuleCat.{u} (GlobalSectionRing (ringSheaf X.O))) :=
  (homotopyGlobalSectionsModules X).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf X.O))
      (ComplexShape.up ℤ))

/-- The natural transformation `Γ(C, -) ⟶ RΓ(C, -)` with values in `D(Γ(C, O))`. -/
abbrev derivedGlobalSectionsModulesUnit :
    homotopyGlobalSectionsModules X ⟶
      DerivedCategory.Qh ⋙ derivedGlobalSectionsModules X :=
  (homotopyGlobalSectionsModules X).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf X.O))
      (ComplexShape.up ℤ))

/-- The forgetful functor from `D(Γ(C, O))` to the derived category of abelian groups. -/
abbrev underlyingDerivedGroup :
    DerivedCategory
        (ModuleCat.{u} (GlobalSectionRing (ringSheaf X.O))) ⥤
      DerivedCategory AddCommGrpCat.{u} :=
  (forget₂ (ModuleCat.{u} (GlobalSectionRing (ringSheaf X.O)))
    AddCommGrpCat.{u}).mapDerivedCategory

/-- The natural transformation from `Γ(C, -)` to the underlying group of
`RΓ(C, -) : D(O) ⥤ D(Γ(C, O))`. -/
def globalSectionsModulesForgetUnit :
    homotopyModuleGlobalSections X ⟶
      DerivedCategory.Qh ⋙ (derivedGlobalSectionsModules X ⋙ underlyingDerivedGroup X) :=
  haveI : (globalSectionsModules X).Additive :=
    globalSectionsFunctor_additive.{u, u, u, u} (ringSheaf X.O)
  Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso
      (F := globalSectionsModules X)
      (G := forget₂
        (ModuleCat.{u} (GlobalSectionRing (ringSheaf X.O)))
        AddCommGrpCat.{u})
      (H := moduleGlobalSections X)
      (eqToIso (globalSectionsModules_comp_forget₂ X))
      (ComplexShape.up ℤ)).inv DerivedCategory.Qh ≫
    Functor.whiskerLeft ((globalSectionsModules X).mapHomotopyCategory (ComplexShape.up ℤ))
        (Functor.mapDerivedCategoryFactorsh
          (forget₂ (ModuleCat.{u} (GlobalSectionRing (ringSheaf X.O)))
            AddCommGrpCat.{u})).inv ≫
      Functor.whiskerRight (derivedGlobalSectionsModulesUnit X) (underlyingDerivedGroup X)

/-- The underlying group of `RΓ(C, -) : D(O) ⥤ D(Γ(C, O))` is a right derived functor of `Γ(C, -)`
with values in abelian groups. -/
theorem isRightDerivedFunctor_globalSectionsModulesForgetUnit :
    (derivedGlobalSectionsModules X ⋙ underlyingDerivedGroup X).IsRightDerivedFunctor
      (globalSectionsModulesForgetUnit X)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf X.O))
        (ComplexShape.up ℤ)) := by
  apply DCAG.Cohomology.Localization.rightDerived_of_kInjectives
  intro I _
  have h : IsIso ((derivedGlobalSectionsModulesUnit X).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} (ringSheaf X.O))
        (ComplexShape.up ℤ)).obj I)) :=
    DCAG.Cohomology.Localization.derivedUnit_isIsoOnKInjective
      (homotopyGlobalSectionsModules X) (derivedGlobalSectionsModules X)
      (derivedGlobalSectionsModulesUnit X) I
  dsimp only [globalSectionsModulesForgetUnit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  infer_instance

/-- The underlying group of `RΓ(C, -) : D(O) ⥤ D(Γ(C, O))` is `RΓ(C, -)` with values in the derived
category of abelian groups. -/
def derivedGlobalSectionsModulesForget :
    derivedGlobalSectionsModules X ⋙ underlyingDerivedGroup X ≅ derivedModuleGlobalSections X :=
  haveI := isRightDerivedFunctor_globalSectionsModulesForgetUnit X
  Functor.rightDerivedUnique _ _ (globalSectionsModulesForgetUnit X)
    (derivedModuleGlobalSectionsUnit X)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf X.O))
      (ComplexShape.up ℤ))

/-! ### `RHom` with values in `D(Γ(C, O))` -/

/-- The functor `(K, L) ↦ RHom(K, L) = RΓ(C, RSheafHom(K, L))` with values in `D(Γ(C, O))`. -/
@[stacks 0B6E "the global derived hom RHom_O(K, L) = RΓ(C, RHom(K, L)) in D(Γ(C, O))"]
def globalDerivedHomModules :
    (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))ᵒᵖ ⥤
      DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) ⥤
        DerivedCategory
          (ModuleCat.{u} (GlobalSectionRing (ringSheaf X.O))) :=
  derivedSheafHomBifunctor X ⋙
    (Functor.whiskeringRight _ _ _).obj (derivedGlobalSectionsModules X)

/-- The underlying group of `RHom(K, -)` with values in `D(Γ(C, O))` is `RHom(K, -)` with values in
the derived category of abelian groups. -/
def globalDerivedHomForget
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (globalDerivedHomModules X).obj (op K) ⋙ underlyingDerivedGroup X ≅
      (globalDerivedHom X).obj (op K) :=
  Functor.isoWhiskerLeft ((derivedSheafHomBifunctor X).obj (op K))
    (derivedGlobalSectionsModulesForget X)

/-- The underlying group of `RHom(K, L) ∈ D(Γ(C, O))` is `globalDerivedHom`. -/
def globalDerivedHomForgetApp
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (underlyingDerivedGroup X).obj (((globalDerivedHomModules X).obj (op K)).obj L) ≅
      ((globalDerivedHom X).obj (op K)).obj L :=
  (globalDerivedHomForget X K).app L

end AlgebraicGeometry.RingedSite

end
