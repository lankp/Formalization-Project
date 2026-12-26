/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.KInjectiveLocalization
public import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.DerivedGlobalSectionsAtATerminalObject
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedInternalHom
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.GlobalDerivedHomOnASpaceDegrees
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace

/-!
# Right derived functors of sections over a terminal object

Let $(\mathcal C, \mathcal O)$ be a ringed site with a terminal object $T$, for instance the site
of open subsets of a ringed space $X$ with $T = X$.  AxiomMath has two models of derived global
sections with values in modules: any right derived functor $R\Gamma$ of the functor
$\Gamma(T, -)$ of sections over $T$, with values in $D(\Gamma(T, \mathcal O))$, as in the
hypercohomology spectral sequence
`Stacks.Cohomology.FilteredComplex.hypercohomologySpectralSequence`, and the functor
`AlgebraicGeometry.RingedSite.derivedGlobalSectionsModules` of compatible families of sections,
with values in the derived category of modules over the ring of compatible families of sections
of $\mathcal O$, as in the global derived hom of [Stacks, Tag 0B6E].  This file identifies the
two after the scalars are forgotten, and deduces that the cohomology of $R\Gamma$ of the derived
sheaf hom of a ringed space computes the morphisms of its derived category.

## Main definitions

* `AlgebraicGeometry.RingedSite.moduleGlobalSectionsIsoSectionsOverObject`: compatible families
  of sections of a sheaf of modules are its sections over a terminal object.
* `AlgebraicGeometry.RingedSite.rightDerivedSectionsForgetIso`: a right derived functor of
  sections over a terminal object, followed by the forgetful functor to abelian groups, is
  `derivedGlobalSectionsModules` followed by the forgetful functor.
* `AlgebraicGeometry.RingedSite.homologyRightDerivedSectionsForgetIso`: the same in cohomology.
* `AlgebraicGeometry.RingedSpace.rightDerivedSectionsForgetIso` and
  `AlgebraicGeometry.RingedSpace.homologyRightDerivedSectionsForgetIso`: the two isomorphisms for
  a ringed space.
* `AlgebraicGeometry.RingedSpace.homologyRightDerivedSectionsDerivedSheafHomAddEquiv`:
  $H^n(R\Gamma(X, R\mathcal{H}om(E, F))) \simeq \operatorname{Hom}_{D(\mathcal O_X)}(E, F[n])$.

## Main results

* `AlgebraicGeometry.RingedSite.isRightDerivedFunctor_rightDerivedSectionsForgetUnit`: a right
  derived functor of sections over an object, followed by the forgetful functor to abelian
  groups, is a right derived functor of the sections over that object as abelian groups.

## Implementation notes

The structure sheaf of rings of a ringed space `X` is spelled `structureSheafRing X` by the
hypercohomology spectral sequence and
`Stacks.SheafOfModules.Tensor.ringSheaf (Stacks.SheafOfModules.ringedSite X.sheaf).O` by the
global derived hom.  The two agree definitionally but not for instance search, so the statements
are proved for a ringed site in the second spelling and specialized to a ringed space in the
first.

The right derived functors are compared by `CategoryTheory.Functor.rightDerivedNatIso` along the
isomorphism of the underived functors, the unit of the derived global sections with forgotten
scalars being `AlgebraicGeometry.RingedSite.isRightDerivedFunctor_globalSectionsModulesForgetUnit`.

## References

* [Stacks, Tags 0B6A, 0B6E, 07A5]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.ModuleSections (moduleGlobalSections
  sectionsOverObject_eq_toSheaf_comp_sheafSections)
open Stacks.Cohomology.Localization (sectionsOverObject)
open Stacks.SheafOfModules.Tensor (ringSheaf)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry.RingedSite

variable (Y : RingedSite.{u, u, u}) {T : Y.C}

/-! ### Compatible families of sections and sections over a terminal object -/

/-- On a ringed site with a terminal object $T$, the compatible families of sections of a sheaf
of modules, as an abelian group, are its sections over $T$, naturally in the sheaf:
`AlgebraicGeometry.RingedSite.moduleGlobalSectionsAtTerminalIso`, with the sections over $T$ read
as `Stacks.Cohomology.Localization.sectionsOverObject`. -/
def moduleGlobalSectionsIsoSectionsOverObject (hT : IsTerminal T) :
    moduleGlobalSections Y ≅ sectionsOverObject Y T :=
  moduleGlobalSectionsAtTerminalIso Y hT ≪≫
    eqToIso (sectionsOverObject_eq_toSheaf_comp_sheafSections Y T).symm

/-! ### Right derived functors of sections over an object -/

variable
  (RΓ : DerivedCategory (SheafOfModules.{u} (ringSheaf Y.O)) ⥤
    DerivedCategory (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T))))
  (α : (SheafOfModules.evaluation (ringSheaf Y.O) (op T)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RΓ)

/-- The comparison from the complex of sections over an object $T$, as a complex of abelian
groups, to a functor $R\Gamma$ on the derived category followed by the forgetful functor: the
comparison `α` for $\Gamma(T, \mathcal O)$-modules, pushed through the forgetful functor. -/
def rightDerivedSectionsForgetUnit :
    (sectionsOverObject Y T).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΓ ⋙
        (forget₂ (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T)))
          AddCommGrpCat.{u}).mapDerivedCategory :=
  Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso
      (F := SheafOfModules.evaluation (ringSheaf Y.O) (op T))
      (G := forget₂ (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T))) AddCommGrpCat.{u})
      (H := sectionsOverObject Y T) (Iso.refl _) (ComplexShape.up ℤ)).inv DerivedCategory.Qh ≫
    Functor.whiskerLeft
        ((SheafOfModules.evaluation (ringSheaf Y.O) (op T)).mapHomotopyCategory
          (ComplexShape.up ℤ))
        (forget₂ (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T)))
          AddCommGrpCat.{u}).mapDerivedCategoryFactorsh.inv ≫
      Functor.whiskerRight α
        (forget₂ (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T)))
          AddCommGrpCat.{u}).mapDerivedCategory

variable (hα : RΓ.IsRightDerivedFunctor α
  (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ)))

include hα in
/-- A right derived functor of the sections over an object $T$ of a ringed site, as
$\Gamma(T, \mathcal O)$-modules, followed by the forgetful functor to abelian groups, is a right
derived functor of the sections over $T$ as abelian groups: the forgetful functor is exact, and
the comparison is invertible on K-injective complexes ([Stacks, Tag 07A5]). -/
theorem isRightDerivedFunctor_rightDerivedSectionsForgetUnit :
    (RΓ ⋙ (forget₂ (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T)))
        AddCommGrpCat.{u}).mapDerivedCategory).IsRightDerivedFunctor
      (rightDerivedSectionsForgetUnit Y RΓ α)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ)) := by
  apply Stacks.Cohomology.Localization.rightDerived_of_kInjectives
  intro I _
  have := Stacks.Cohomology.Localization.derivedUnit_isIsoOnKInjective _ RΓ α I
  dsimp only [rightDerivedSectionsForgetUnit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  infer_instance

/-- On a ringed site with a terminal object $T$, a right derived functor $R\Gamma$ of the
sections over $T$, followed by the forgetful functor from $\Gamma(T, \mathcal O)$-modules to
abelian groups, is the derived functor
`AlgebraicGeometry.RingedSite.derivedGlobalSectionsModules` of compatible families of sections
followed by the forgetful functor to abelian groups. -/
def rightDerivedSectionsForgetIso (hT : IsTerminal T) :
    RΓ ⋙ (forget₂ (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T)))
        AddCommGrpCat.{u}).mapDerivedCategory ≅
      derivedGlobalSectionsModules Y ⋙ underlyingDerivedGroup Y :=
  have := isRightDerivedFunctor_rightDerivedSectionsForgetUnit Y RΓ α hα
  have := isRightDerivedFunctor_globalSectionsModulesForgetUnit Y
  Functor.rightDerivedNatIso _ _ (rightDerivedSectionsForgetUnit Y RΓ α)
    (globalSectionsModulesForgetUnit Y)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ))
    (Functor.isoWhiskerRight (Stacks.Homology.mapHomotopyCategoryIso
      (moduleGlobalSectionsIsoSectionsOverObject Y hT).symm (ComplexShape.up ℤ))
      DerivedCategory.Qh)

/-- On a ringed site with a terminal object $T$, the cohomology of a right derived functor
$R\Gamma$ of the sections over $T$, as an abelian group, is the cohomology of the derived functor
of compatible families of sections, naturally in the object of the derived category. -/
def homologyRightDerivedSectionsForgetIso (hT : IsTerminal T) (n : ℤ) :
    RΓ ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T))) n ⋙
        forget₂ (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T))) AddCommGrpCat.{u} ≅
      derivedGlobalSectionsModules Y ⋙ underlyingDerivedGroup Y ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} n :=
  Functor.isoWhiskerLeft RΓ (Stacks.Homology.derivedHomologyIso
      (forget₂ (ModuleCat.{u} ((ringSheaf Y.O).obj.obj (op T))) AddCommGrpCat.{u}) n).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (rightDerivedSectionsForgetIso Y RΓ α hα hT)
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n) ≪≫
    Functor.associator _ _ _

end AlgebraicGeometry.RingedSite

namespace AlgebraicGeometry.RingedSpace

open Stacks.Cohomology.HypercohomologyEdge.HomologyComparison (homotopySections)

variable (X : RingedSpace.{u, u})
  (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
  (α : homotopySections (structureSheafRing X) (⊤ : Opens X.carrier) ⟶ DerivedCategory.Qh ⋙ RΓ)
  [hα : RΓ.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))]

/-- Any right derived functor $R\Gamma$ of the global sections functor of a ringed space $X$,
followed by the forgetful functor from $\Gamma(X, \mathcal O_X)$-modules to abelian groups, is
the derived global sections `AlgebraicGeometry.RingedSite.derivedGlobalSectionsModules` of the
ringed site of $X$ followed by the forgetful functor to abelian groups. -/
def rightDerivedSectionsForgetIso :
    RΓ ⋙ (forget₂ (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤)))
        AddCommGrpCat.{u}).mapDerivedCategory ≅
      RingedSite.derivedGlobalSectionsModules (Stacks.SheafOfModules.ringedSite X.sheaf) ⋙
        RingedSite.underlyingDerivedGroup (Stacks.SheafOfModules.ringedSite X.sheaf) :=
  RingedSite.rightDerivedSectionsForgetIso (Stacks.SheafOfModules.ringedSite X.sheaf)
    (T := (⊤ : Opens X.carrier)) RΓ α hα isTerminalTop

/-- The cohomology of any right derived functor $R\Gamma$ of the global sections functor of a
ringed space $X$, as an abelian group, is the cohomology of the derived global sections of the
ringed site of $X$, naturally in the object of the derived category. -/
def homologyRightDerivedSectionsForgetIso (n : ℤ) :
    RΓ ⋙ DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n ⋙
        forget₂ (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) AddCommGrpCat.{u} ≅
      RingedSite.derivedGlobalSectionsModules (Stacks.SheafOfModules.ringedSite X.sheaf) ⋙
        RingedSite.underlyingDerivedGroup (Stacks.SheafOfModules.ringedSite X.sheaf) ⋙
          DerivedCategory.homologyFunctor AddCommGrpCat.{u} n :=
  RingedSite.homologyRightDerivedSectionsForgetIso (Stacks.SheafOfModules.ringedSite X.sheaf)
    (T := (⊤ : Opens X.carrier)) RΓ α hα isTerminalTop n

/-- **The cohomology of the derived sheaf hom computes morphisms in the derived category.**  For
a right derived functor $R\Gamma$ of the global sections functor of a ringed space $X$ and
objects $E$, $F$ of $D(\mathcal O_X)$, the group underlying
$H^n(R\Gamma(X, R\mathcal{H}om(E, F)))$ is $\operatorname{Hom}_{D(\mathcal O_X)}(E, F[n])$: the
comparison `AlgebraicGeometry.RingedSpace.homologyRightDerivedSectionsForgetIso` followed by
`Stacks.SheafOfModules.globalDerivedHomHomologyEquiv` ([Stacks, Tag 0B6A]). -/
def homologyRightDerivedSectionsDerivedSheafHomAddEquiv
    (E F : DerivedCategory (Stacks.SheafOfModules.StructureSheafModules X.sheaf)) (n : ℤ) :
    ((DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n).obj
        (RΓ.obj (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))) ≃+
      (E ⟶ F⟦n⟧) :=
  (((homologyRightDerivedSectionsForgetIso X RΓ α n).app
      (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj
        F)).addCommGroupIsoToAddEquiv).trans
    (Stacks.SheafOfModules.globalDerivedHomHomologyEquiv X.sheaf E F n)

include α in
/-- For a right derived functor $R\Gamma$ of the global sections functor of a ringed space $X$,
the group underlying $H^n(R\Gamma(X, R\mathcal{H}om(E, F)))$ is isomorphic to
$\operatorname{Hom}_{D(\mathcal O_X)}(E, F[n])$. -/
theorem nonempty_homology_rightDerivedSections_derivedSheafHom_addEquiv
    (E F : DerivedCategory (Stacks.SheafOfModules.StructureSheafModules X.sheaf)) (n : ℤ) :
    Nonempty (((DerivedCategory.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n).obj
        (RΓ.obj (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))) ≃+
      (E ⟶ F⟦n⟧)) :=
  ⟨homologyRightDerivedSectionsDerivedSheafHomAddEquiv X RΓ α E F n⟩

end AlgebraicGeometry.RingedSpace
