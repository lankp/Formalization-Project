/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToSheafColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits

/-!
# The underlying abelian sheaf of a colimit of sheaves of modules
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u v₂ u₂

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {K : GrothendieckTopology C} (R : Sheaf K RingCat.{w})
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The functor from sheaves of `R`-modules to abelian sheaves preserves colimits of shape `J` if
abelian groups have them. -/
theorem preservesColimitsOfShape_toSheaf {J : Type u₂} [Category.{v₂} J]
    [HasColimitsOfShape J AddCommGrpCat.{w}] :
    PreservesColimitsOfShape J (SheafOfModules.toSheaf.{w} R) := by
  have hcomp : PreservesColimitsOfShape J
      (PresheafOfModules.sheafification (R := R) (𝟙 R.obj) ⋙ SheafOfModules.toSheaf.{w} R) :=
    preservesColimitsOfShape_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm
  have hfull : (SheafOfModules.forget R ⋙
      PresheafOfModules.restrictScalars (𝟙 R.obj)).Full :=
    (PresheafOfModules.sheafificationAdjunction
      (R := R) (𝟙 R.obj)).fullyFaithfulROfIsIsoCounit.full
  have hfaithful : (SheafOfModules.forget R ⋙
      PresheafOfModules.restrictScalars (𝟙 R.obj)).Faithful :=
    (PresheafOfModules.sheafificationAdjunction
      (R := R) (𝟙 R.obj)).fullyFaithfulROfIsIsoCounit.faithful
  exact ((PresheafOfModules.sheafificationAdjunction (R := R)
    (𝟙 R.obj)).preservesColimitsOfShape_iff _ J).2 hcomp

end SheafOfModules
