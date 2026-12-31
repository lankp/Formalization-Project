/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/BaseChangeMapAsMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.Categories.Adjunction.BaseChangeSquare

/-!
# The derived base change map as the base change map of adjunctions

Let `g' ≫ f = f' ≫ g` be a commutative square of ringed spaces, with `f : X ⟶ Y`, `f' : X' ⟶ Y'`,
`g : Y' ⟶ Y` and `g' : X' ⟶ X`. The derived base change map `Lg^* Rf_* K ⟶ Rf'_* Lg'^* K` is the
base change map `DCAG.CategoryTheory.BaseChange.map` of the two derived adjunctions.

## Main results

* `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap_eq_map`: the statement.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)

universe u

namespace DCAG.Cohomology.DerivedBaseChange

attribute [local instance 10000] HasDerivedCategory.standard

/-- A mate, read as a base change map. -/
theorem _root_.DCAG.CategoryTheory.BaseChange.mateEquiv_app_eq_map {A B A' B' : Type*}
    [Category A] [Category B] [Category A'] [Category B']
    {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
    {Lg : A ⥤ A'} {Lg' : B ⥤ B'} {Lc : A ⥤ B'}
    (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc) (K : B) :
    (mateEquiv adjf adjf' (TwoSquare.mk _ _ _ _ (eg.hom ≫ ef.inv))).app K =
      DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef K := rfl

namespace Mate

variable {X' X S' S : RingedSpace.{u, u}}
  {Lf : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
  {Lg : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S'))}
  {Lf' : DerivedCategory (SheafOfModules.{u} (structureSheafRing S')) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
  {Lg' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
  {Lc : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
  {Rf : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S))}
  {Rf' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X')) ⥤
    DerivedCategory (SheafOfModules.{u} (structureSheafRing S'))}

/-- `Mate.derivedBaseChangeMap` is the mate at a component. -/
theorem derivedBaseChangeMap_eq_mateEquiv_app (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf')
    (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    derivedBaseChangeMap adjf adjf' eg ef K =
      (mateEquiv adjf adjf' (TwoSquare.mk _ _ _ _ (eg.hom ≫ ef.inv))).app K := rfl

end Mate

/-- The derived base change map `Lg^* Rf_* K ⟶ Rf'_* Lg'^* K` is the base change map
`DCAG.CategoryTheory.BaseChange.map` of the derived adjunctions ([Stacks, Tag 08HY]). -/
theorem derivedBaseChangeMap_eq_map {X' X S' S : RingedSpace.{u, u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    derivedBaseChangeMap g' f' f g sq K =
      DCAG.CategoryTheory.BaseChange.map (derivedAdjunction f) (derivedAdjunction f')
        (derivedPullbackCompIsoLeft g' f' f g sq) (derivedPullbackCompIsoCanonical g' f) K :=
  (Mate.derivedBaseChangeMap_eq_mateEquiv_app _ _ _ _ K).trans
    (DCAG.CategoryTheory.BaseChange.mateEquiv_app_eq_map _ _ _ _ K)

end DCAG.Cohomology.DerivedBaseChange
