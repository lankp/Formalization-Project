/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SitePointStalkColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Stalks at a point of a site preserve colimits

## References

* [Stacks Project, Tag 04EQ](https://stacks.math.columbia.edu/tag/04EQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace DCAG

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{w})
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The stalk of a sheaf of modules at a point of a site preserves colimits of shapes in `Type 0`.
-/
noncomputable instance preservesColimits_sheafModuleFiber (Φ : J.Point.{w}) :
    PreservesColimitsOfSize.{0, 0} (sheafModuleFiber Φ R) := by
  have h0 : PreservesColimitsOfSize.{0, 0} (SheafOfModules.toSheaf.{w} R) :=
    have hsize : PreservesColimitsOfSize.{max u w, w} (SheafOfModules.toSheaf.{w} R) :=
      inferInstance
    preservesSmallestColimits_of_preservesColimits _
  have hcomp : PreservesColimitsOfSize.{0, 0}
      (SheafOfModules.toSheaf.{w} R ⋙ Φ.sheafFiber (A := AddCommGrpCat.{w})) := inferInstance
  have hforget : PreservesColimitsOfSize.{0, 0} (sheafModuleFiber Φ R ⋙
      forget₂ (ModuleCat.{w} ((Φ.presheafFiber (A := RingCat.{w})).obj R.obj))
        AddCommGrpCat.{w}) :=
    preservesColimits_of_natIso (sheafModuleFiberCompForget₂ Φ R).symm
  have hreflects : ReflectsColimitsOfSize.{0, 0}
      (forget₂ (ModuleCat.{w} ((Φ.presheafFiber (A := RingCat.{w})).obj R.obj))
        AddCommGrpCat.{w}) := reflectsColimits_of_reflectsIsomorphisms
  exact preservesColimits_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{w} ((Φ.presheafFiber (A := RingCat.{w})).obj R.obj))
      AddCommGrpCat.{w})

/-- The stalk of a sheaf of modules over a sheaf of commutative rings, as a module over the stalk of
the rings, preserves colimits of shapes in `Type 0`. -/
noncomputable instance preservesColimits_sheafModuleFiberOfCommRing (Φ : J.Point.{w})
    (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] :
    PreservesColimitsOfSize.{0, 0} (sheafModuleFiberOfCommRing Φ O) := by
  change PreservesColimitsOfSize.{0, 0}
    (sheafModuleFiber Φ (commRingSheafToRingSheaf O) ⋙
      ModuleCat.restrictScalars.{w} (commRingSheafFiberIso Φ O).inv.hom)
  infer_instance

end DCAG
