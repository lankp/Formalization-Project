/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ChangeOfRingsExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction

/-!
# Two constructions of extension of scalars

## Main definitions

* `DCAG.SheafOfModules.ChangeOfRings.extendScalarsIsoTensor`: the left adjoint of restriction of
  scalars is the sheafification of the tensor product on sections.

## References

* [The Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [The Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v' u' u

namespace DCAG.SheafOfModules.ChangeOfRings

section ExtendScalars

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{u}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₁))
  (h₂ : Presheaf.IsSheaf J (DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf A₂))
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The left adjoint of restriction of scalars of sheaves of modules is the sheafification of the
tensor product on sections. -/
def extendScalarsIsoTensor :
    DCAG.Sheaves.ModuleAdjunction.extendScalars
        (DCAG.Sheaves.RingedToposModules.commRingSheafMap J θ h₁ h₂)
      ≅ DCAG.Sheaves.RingedToposModules.extendScalars J θ h₁ h₂ :=
  Adjunction.leftAdjointUniq
    (DCAG.Sheaves.ModuleAdjunction.extendRestrictScalarsAdjunction _)
    (DCAG.Sheaves.RingedToposModules.extendRestrictScalarsAdjunction J θ h₁ h₂)

end ExtendScalars

end DCAG.SheafOfModules.ChangeOfRings
