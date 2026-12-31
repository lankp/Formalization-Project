/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/OverFunctorFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Preliminaries.ModulesOnSites.OverFunctorExact

/-!
# Restriction of free sheaves of modules to a slice site

Let `R` be a sheaf of rings on a site `C`.

## Main definitions

* `SheafOfModules.overFunctorUnitIso`: restriction to the slice over `x` sends the unit to the unit.
* `SheafOfModules.overFunctorFreeIso`, `SheafOfModules.overMapFreeIso`: restriction to a slice, and
  between slices, sends free sheaves of modules to free sheaves of modules.

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public section

universe v v₁ u₁ u

open CategoryTheory CategoryTheory.Limits Opposite

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})

section Unit

/-- Restriction to the slice over `x` sends the unit to the unit. -/
@[simps! +dsimpLhs]
noncomputable def overFunctorUnitIso (x : C) :
    (overFunctor.{u} R x).obj (unit R) ≅ unit (R.over x) :=
  Iso.refl _

end Unit

section OverFunctorFree

variable [HasBinaryProducts C] [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (x : C) [HasSheafify (J.over x) AddCommGrpCat.{u}]
  [(J.over x).WEqualsLocallyBijective AddCommGrpCat.{u}] (I : Type u)

/-- Restriction to the slice over `x` sends the free sheaf of modules on `I` to that on `I`. -/
noncomputable def overFunctorFreeIso :
    free (R := R.over x) I ≅ (overFunctor.{u} R x).obj (free I) :=
  mapFreeIso (overFunctor.{u} R x) I (overFunctorUnitIso R x).symm

end OverFunctorFree

section OverMapFree

variable [HasPullbacks C] {x y : C} (f : x ⟶ y)
  [HasSheafify (J.over y) AddCommGrpCat.{u}]
  [(J.over y).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (J.over x) AddCommGrpCat.{u}]
  [(J.over x).WEqualsLocallyBijective AddCommGrpCat.{u}] (I : Type u)

/-- Restriction along `f : x ⟶ y` between slices sends the free sheaf of modules on `I` to that on
`I`. -/
noncomputable def overMapFreeIso :
    free (R := R.over x) I ≅ (overMap.{u} R f).obj (free I) :=
  mapFreeIso (overMap.{u} R f) I (overMapUnitIso f).symm

/-- The isomorphism `overMapFreeIso` is compatible with the inclusions of the summands. -/
@[reassoc]
lemma ιFree_overMapFreeIso_hom (i : I) :
    ιFree (R := R.over x) i ≫ (overMapFreeIso R f I).hom =
      (overMapUnitIso f).inv ≫ (overMap.{u} R f).map (ιFree i) :=
  ιFree_mapFreeIso_hom _ _ _ _

/-- The lemma `ιFree_overMapFreeIso_hom` without the morphism `(overMapUnitIso f).inv`, which is the
identity. -/
@[reassoc]
lemma ιFree_overMapFreeIso_hom' (i : I) :
    ιFree (R := R.over x) i ≫ (overMapFreeIso R f I).hom =
      (overMap.{u} R f).map (ιFree i) :=
  (ιFree_overMapFreeIso_hom R f I i).trans (Category.id_comp _)

end OverMapFree

end SheafOfModules

end
