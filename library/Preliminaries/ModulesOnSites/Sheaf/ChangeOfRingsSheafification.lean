/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ChangeOfRingsSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Preliminaries.ModulesOnSites.DifferentialsComparisonMap
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
import Preliminaries.Tags.StacksAttribute

/-!
# Extension of scalars for sheaves of modules

## Main definitions

* `DCAG.Sheaves.ChangeOfRings.changeOfRings`: the sheafification of the sectionwise tensor product,
  for a morphism of sheaves of commutative rings.

## References

* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
-/

@[expose] public section

universe v v' u

open CategoryTheory

namespace DCAG.Sheaves.ChangeOfRings

variable {C : Type u} [Category.{v'} C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable {O₁ O₂ : Sheaf J CommRingCat.{u}} (f : O₁ ⟶ O₂)

/-- Extension of scalars for sheaves of modules along a morphism of sheaves of commutative
rings. It is the sectionwise tensor-product presheaf, followed by sheafification. -/
noncomputable def changeOfRings
    [HasWeakSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}] :
    SheafOfModules.{max u v} (DCAG.Sheaves.Differentials.ringSheaf O₁) ⥤
      SheafOfModules.{max u v} (DCAG.Sheaves.Differentials.ringSheaf O₂) := by
  let S := PresheafOfModules.sheafification.{max u v, v', u, u}
    (𝟙 (DCAG.Sheaves.Differentials.ringSheaf O₂).obj)
  exact SheafOfModules.forget (DCAG.Sheaves.Differentials.ringSheaf O₁) ⋙
    DCAG.PresheafOfModules.ChangeOfRings.changeOfRings.{u, v', u, max u v} f.hom ⋙ S

end DCAG.Sheaves.ChangeOfRings

@[expose] public section

add_to_stacks 03CZ DCAG.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction

end
