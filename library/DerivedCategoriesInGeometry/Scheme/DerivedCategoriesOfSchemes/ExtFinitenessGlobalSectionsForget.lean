/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/ExtFinitenessGlobalSectionsForget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.CohomologyOnSites.DerivedSections.DerivedGlobalSectionsOfModules
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# Derived global sections over a base ring as abelian groups

Let `f : X ⟶ Spec A` be a scheme over a commutative ring `A`. The derived global sections functor
`D(𝒪_X) ⥤ D(A)`, followed by the forgetful functor to `D(Ab)`, is the derived global sections
functor of the ringed site of opens of `X`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProperSupportCoherent.abelianGlobalSectionsTopIso`: global sections of an
  abelian sheaf on the site of opens of a space are its sections over the space.
* `DCAG.AlgebraicGeometry.ProperSupportCoherent.derivedLinearSectionsForgetIso`: the comparison for
  a linear sections functor on a ringed site.
* `DCAG.AlgebraicGeometry.ProperSupportCoherent.derivedGlobalSectionsOverForgetIso`: the comparison
  for `X`.
* `DCAG.AlgebraicGeometry.ProperSupportCoherent.homologyZeroForgetNatIso`: the comparison on `H⁰`.

## References

* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.ModuleSections

universe u

namespace DCAG.AlgebraicGeometry.ProperSupportCoherent

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Compatible families of sections are the sections over the whole space -/

section Terminal

variable {Y : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} Y)

/-- The compatible families of sections of an abelian sheaf on a space `Y` are its sections over
`Y`. -/
def abelianGlobalSectionsTopIso :
    _root_.AlgebraicGeometry.RingedSite.abelianGlobalSectionsFunctor
        (DCAG.SheafOfModules.ringedSite Rc) ≅
      (sheafSections (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj (op ⊤) :=
  NatIso.ofComponents
    (fun F ↦
      { hom := AddCommGrpCat.ofHom
          { toFun := fun s ↦ s.val (op ⊤)
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
        inv := AddCommGrpCat.ofHom
          { toFun := fun x ↦
              ⟨fun U ↦ F.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op x, by
                intro U V g
                calc (F.obj.map g) ((F.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op) x)
                    = (F.obj.map ((homOfLE (le_top : U.unop ≤ ⊤)).op ≫ g)) x := by
                      rw [F.obj.map_comp]; rfl
                  _ = (F.obj.map (homOfLE (le_top : V.unop ≤ ⊤)).op) x := by
                      rw [show (homOfLE (le_top : U.unop ≤ ⊤)).op ≫ g = (homOfLE le_top).op from
                        Quiver.Hom.unop_inj (Subsingleton.elim _ _)]⟩
            map_zero' := by ext U; exact map_zero _
            map_add' := by intros; ext U; exact map_add _ _ _ }
        hom_inv_id := by
          ext s
          refine Subtype.ext (funext fun U ↦ ?_)
          exact s.property (homOfLE (le_top : U.unop ≤ ⊤)).op
        inv_hom_id := by
          ext x
          change (F.obj.map (homOfLE (le_top : (⊤ : Opens Y) ≤ ⊤)).op) x = x
          rw [show (homOfLE (le_top : (⊤ : Opens Y) ≤ ⊤)).op = 𝟙 (op (⊤ : Opens Y)) from
            Quiver.Hom.unop_inj (Subsingleton.elim _ _), CategoryTheory.Functor.map_id]
          rfl })
    (fun _ ↦ by ext s; rfl)

end Terminal

/-! ### Derived global sections of a ringed site, with the scalars forgotten -/

section Generic

variable {Z : _root_.AlgebraicGeometry.RingedSite.{u, u, u}} {R : Type u} [CommRing R]
  (S : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) ⥤ ModuleCat.{u} R)
  [S.Additive]

/-- An `R`-linear sections functor, from the homotopy category of complexes of `𝒪`-modules to
`D(R)`. -/
abbrev homotopyLinearSections :
    HomotopyCategory (_root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O))
        (ComplexShape.up ℤ) ⥤
      DerivedCategory (ModuleCat.{u} R) :=
  S.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The total right derived functor of an `R`-linear sections functor. -/
abbrev derivedLinearSections :
    DerivedCategory (_root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)) ⥤
      DerivedCategory (ModuleCat.{u} R) :=
  (homotopyLinearSections S).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso
      (_root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)) (ComplexShape.up ℤ))

/-- The map from the sections of a complex to its derived sections. -/
abbrev derivedLinearSectionsUnit :
    homotopyLinearSections S ⟶ DerivedCategory.Qh ⋙ derivedLinearSections S :=
  (homotopyLinearSections S).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso
      (_root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)) (ComplexShape.up ℤ))

variable (e : S ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ≅ moduleGlobalSections Z)

/-- The map from the sections of a complex, as abelian groups, to its `R`-linear derived sections
with the scalars forgotten. -/
def linearSectionsForgetUnit :
    homotopyModuleGlobalSections Z ⟶
      DerivedCategory.Qh ⋙ (derivedLinearSections S ⋙
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapDerivedCategory) :=
  Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso
      (F := S) (G := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
      (H := moduleGlobalSections Z) e (ComplexShape.up ℤ)).inv DerivedCategory.Qh ≫
    Functor.whiskerLeft (S.mapHomotopyCategory (ComplexShape.up ℤ))
        (Functor.mapDerivedCategoryFactorsh
          (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})).inv ≫
      Functor.whiskerRight (derivedLinearSectionsUnit S)
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapDerivedCategory

/-- An `R`-linear derived sections functor, with the scalars forgotten, is a right derived functor
of the global sections functor with values in abelian groups. -/
theorem isRightDerivedFunctor_linearSectionsForgetUnit :
    (derivedLinearSections S ⋙
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapDerivedCategory).IsRightDerivedFunctor
      (linearSectionsForgetUnit S e)
      (HomotopyCategory.quasiIso
        (_root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O))
        (ComplexShape.up ℤ)) := by
  apply DCAG.Cohomology.Localization.rightDerived_of_kInjectives
    (C := _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O))
    (H := DerivedCategory AddCommGrpCat.{u})
  intro I _
  have : IsIso ((derivedLinearSectionsUnit S).app
      ((HomotopyCategory.quotient
        (_root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O))
        (ComplexShape.up ℤ)).obj I)) :=
    DCAG.Cohomology.Localization.derivedUnit_isIsoOnKInjective
      (C := _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O))
      (H := DerivedCategory (ModuleCat.{u} R))
      (homotopyLinearSections S) (derivedLinearSections S) (derivedLinearSectionsUnit S) I
  dsimp only [linearSectionsForgetUnit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  infer_instance

/-- Let the `R`-linear sections functor `S`, with the scalars forgotten, be the global sections
functor of the ringed site. Then the same holds for the derived functors. -/
def derivedLinearSectionsForgetIso :
    derivedLinearSections S ⋙
        (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).mapDerivedCategory ≅
      derivedModuleGlobalSections Z :=
  haveI := isRightDerivedFunctor_linearSectionsForgetUnit S e
  Functor.rightDerivedUnique _ _ (linearSectionsForgetUnit S e)
    (derivedModuleGlobalSectionsUnit Z)
    (HomotopyCategory.quasiIso
      (_root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O)) (ComplexShape.up ℤ))

end Generic

/-! ### The underived comparison -/

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

/-- The global sections of a sheaf of modules on a scheme over `A`, as an `A`-module, for the ringed
site of opens. -/
abbrev siteSections :
    _root_.SheafOfModules.{u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O) ⥤
      ModuleCat.{u} A :=
  _root_.SheafOfModules.evaluation
      (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O) (op ⊤) ⋙
    ModuleCat.restrictScalars (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop).hom)

/-- The functor of global sections over `A` is additive. -/
instance siteSections_additive : (siteSections f).Additive where
  map_add := rfl

/-- The global sections over `A`, with the scalars forgotten, are the global sections of the ringed
site of `X`. -/
def siteSectionsForgetIso :
    siteSections f ⋙ forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} ≅
      moduleGlobalSections (DCAG.SheafOfModules.ringedSite X.sheaf) :=
  DCAG.Cohomology.ModuleComparison.evaluationCompForgetIso
      (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O) ⊤ ≪≫
    Functor.isoWhiskerLeft
      (_root_.SheafOfModules.toSheaf
        (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O))
      (abelianGlobalSectionsTopIso X.sheaf).symm

/-! ### The derived comparison -/

/-- The derived global sections over `A`, with the scalars forgotten, are the derived global
sections of the ringed site of `X`. -/
def derivedGlobalSectionsOverForgetIso :
    derivedGlobalSectionsOver f ⋙
        (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).mapDerivedCategory ≅
      derivedModuleGlobalSections (DCAG.SheafOfModules.ringedSite X.sheaf) :=
  derivedLinearSectionsForgetIso (siteSections f) (siteSectionsForgetIso f)

/-! ### Degree zero -/

/-- The group underlying the `A`-module `H⁰(RΓ(X, E))` is `H⁰` of the derived global sections of `E`
on the ringed site of `X`, naturally in `E`. -/
def homologyZeroForgetNatIso :
    derivedGlobalSectionsOver f ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0 ⋙
        forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} ≅
      derivedModuleGlobalSections (DCAG.SheafOfModules.ringedSite X.sheaf) ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0 :=
  Functor.isoWhiskerLeft (derivedGlobalSectionsOver f)
      (DCAG.Homology.derivedHomologyIso
        (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}) 0).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedGlobalSectionsOverForgetIso f)
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0)

/-- The isomorphism `homologyZeroForgetNatIso` at an object. -/
def homologyZeroForgetIso (E : DerivedCategory X.Modules) :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj
          ((derivedGlobalSectionsOver f).obj E)) ≅
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
        ((derivedModuleGlobalSections (DCAG.SheafOfModules.ringedSite X.sheaf)).obj E) :=
  (homologyZeroForgetNatIso f).app E

end DCAG.AlgebraicGeometry.ProperSupportCoherent
