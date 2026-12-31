/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SitePointStalkAdditive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Stalks of modules at a point of a site are additive

## References

* [Stacks Project, Tag 04EQ](https://stacks.math.columbia.edu/tag/04EQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace DCAG

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C}

/-- The restriction of presheaves of modules to the neighbourhoods of a point is additive. -/
instance additive_pushforward_pi (Φ : J.Point.{w}) (R : Cᵒᵖ ⥤ RingCat.{w}) :
    (PresheafOfModules.pushforward.{w}
      (F := Functor.Elements.π Φ.fiber) (R := R) (𝟙 _)).Additive where
  map_add := by intros; rfl

/-- The functor that takes a presheaf of modules on the neighbourhoods of a point to its colimit is
additive. -/
instance additive_colimitFunctor (Φ : J.Point.{w}) (R : Cᵒᵖ ⥤ RingCat.{w}) :
    (PresheafOfModules.colimitFunctor
      (Φ.isColimitPresheafFiberCocone (A := RingCat.{w}) R)).Additive :=
  haveI : (PresheafOfModules.constFunctor.{w}
      (Φ.presheafFiberCocone (A := RingCat.{w}) R)).Additive := ⟨by intros; rfl⟩
  Adjunction.left_adjoint_additive (PresheafOfModules.colimitAdjunction _)

/-- The stalk of a presheaf of modules at a point of a site is an additive functor. -/
instance additive_presheafModuleFiber (Φ : J.Point.{w}) (R : Cᵒᵖ ⥤ RingCat.{w}) :
    (presheafModuleFiber Φ R).Additive :=
  inferInstanceAs (PresheafOfModules.pushforward.{w}
      (F := Functor.Elements.π Φ.fiber) (R := R) (𝟙 _) ⋙
    PresheafOfModules.colimitFunctor
      (Φ.isColimitPresheafFiberCocone (A := RingCat.{w}) R)).Additive

/-- The stalk of a sheaf of modules at a point of a site is an additive functor. -/
instance additive_sheafModuleFiber (Φ : J.Point.{w}) (R : Sheaf J RingCat.{w}) :
    (sheafModuleFiber Φ R).Additive :=
  inferInstanceAs (SheafOfModules.forget R ⋙ presheafModuleFiber Φ R.obj).Additive

/-- The stalk of a sheaf of modules over a sheaf of commutative rings, as a module over the stalk of
the rings, is an additive functor. -/
instance additive_sheafModuleFiberOfCommRing (Φ : J.Point.{w}) (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] :
    (sheafModuleFiberOfCommRing Φ O).Additive :=
  inferInstanceAs (sheafModuleFiber Φ (commRingSheafToRingSheaf O) ⋙
    ModuleCat.restrictScalars.{w} (commRingSheafFiberIso Φ O).inv.hom).Additive

end DCAG
