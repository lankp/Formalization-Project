/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/UnitEndGlobalSmul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsAndPushforward

/-!
# Endomorphisms of the structure sheaf as multiplication by global sections

Let `R` be a sheaf of rings on a site whose rings of sections are commutative.
`DCAG.Cohomology.SiteModules.unitEndEquiv` identifies the global sections of `R` with the
endomorphisms of the free module `R` of rank one, a section acting by right multiplication
(`DCAG.Cohomology.SiteModules.unitEnd`).  When the sections commute, right multiplication is
the multiplication `DCAG.Cohomology.SiteModules.globalSmul` by which global sections act on
every sheaf of `R`-modules; so an endomorphism `t` of `R` is multiplication by its value at `1`.

## Main results

* `DCAG.Cohomology.SiteModules.unitEnd_eq_globalSmul`: right multiplication by a global
  section on `R` is `DCAG.Cohomology.SiteModules.globalSmul` at `R`.
* `DCAG.Cohomology.SiteModules.eq_globalSmul_unitEndSection`: an endomorphism `t` of `R` is
  multiplication by the global section `DCAG.Cohomology.SiteModules.unitEndSection t`.
-/

@[expose] public section

open CategoryTheory
open scoped IsMulCommutative

universe v u w

namespace DCAG.Cohomology.SiteModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{w}) [∀ X : Cᵒᵖ, IsMulCommutative (R.obj.obj X)]

/-- Right multiplication by a global section on the free module of rank one is multiplication by
that global section, the sections of `R` commuting. -/
theorem unitEnd_eq_globalSmul (a : GlobalSectionRing R) :
    unitEnd R a = globalSmul R a (SheafOfModules.unit R) :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun X =>
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      (unitEnd_app_apply R a X x).trans (mul_comm (G := R.obj.obj X) x (a.1 X))))

/-- **An endomorphism of the free module of rank one is multiplication by its value at `1`.** -/
theorem eq_globalSmul_unitEndSection
    (t : SheafOfModules.unit R ⟶ SheafOfModules.unit R) :
    t = globalSmul R (unitEndSection R t) (SheafOfModules.unit R) :=
  ((unitEndEquiv R).apply_symm_apply t).symm.trans (unitEnd_eq_globalSmul R _)

end DCAG.Cohomology.SiteModules

end
