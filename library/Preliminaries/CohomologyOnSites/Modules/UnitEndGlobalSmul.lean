/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/UnitEndGlobalSmul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsAndPushforward

/-!
# Endomorphisms of a sheaf of commutative rings

Let `R` be a sheaf of commutative rings on a site. Every endomorphism of the `R`-module `R` is the
multiplication by its value at `1`.

## Main results

* `DCAG.Cohomology.SiteModules.unitEnd_eq_globalSmul`: the endomorphism `unitEnd` of a global
  section is the multiplication `globalSmul`.
* `DCAG.Cohomology.SiteModules.eq_globalSmul_unitEndSection`: every endomorphism of `R` is such a
  multiplication.
-/

@[expose] public section

open CategoryTheory
open scoped IsMulCommutative

universe v u w

namespace DCAG.Cohomology.SiteModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{w}) [∀ X : Cᵒᵖ, IsMulCommutative (R.obj.obj X)]

/-- For commutative rings the right multiplication `unitEnd` by a global section is the
multiplication `globalSmul`. -/
theorem unitEnd_eq_globalSmul (a : GlobalSectionRing R) :
    unitEnd R a = globalSmul R a (SheafOfModules.unit R) :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun X ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦
      (unitEnd_app_apply R a X x).trans (mul_comm (G := R.obj.obj X) x (a.1 X))))

/-- An endomorphism of the `R`-module `R` is the multiplication by its value at `1`. -/
theorem eq_globalSmul_unitEndSection
    (t : SheafOfModules.unit R ⟶ SheafOfModules.unit R) :
    t = globalSmul R (unitEndSection R t) (SheafOfModules.unit R) :=
  ((unitEndEquiv R).apply_symm_apply t).symm.trans (unitEnd_eq_globalSmul R _)

end DCAG.Cohomology.SiteModules

end
