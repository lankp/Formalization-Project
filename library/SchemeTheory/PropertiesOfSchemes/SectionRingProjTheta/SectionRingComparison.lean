/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRingProjTheta/SectionRingComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAvoidance.Basic
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.DegreeZeroLocalizationLift
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.LocalizationMap
public import SchemeTheory.PropertiesOfSchemes.PowerFamilyBridge.Basic

/-!
# Two definitions of the tensor powers of an invertible module

## Main definitions

* `DCAG.SectionRingProjTheta.powIso`: the isomorphism between `MonoidalCategory.tensorPow L n` and
  `DCAG.SheafOfModules.TensorPower.tensorPower 𝒪 h𝒪 L n`.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory Category MonoidalCategory Limits Opposite
open DCAG.SheafOfModules.TensorSheafification

open scoped DirectSum

universe v u w

namespace DCAG.SectionRingProjTheta

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [HasTerminal C]
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.braidedCategory

variable (L : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))
  [DCAG.SheafOfModules.IsInvertible 𝒪 h𝒪 L]

/-- The isomorphism between the powers `MonoidalCategory.tensorPow L n` and
`TensorPower.tensorPower 𝒪 h𝒪 L n`. -/
def powIso (n : ℕ) :
    MonoidalCategory.tensorPow L n ≅
      DCAG.SheafOfModules.TensorPower.tensorPower 𝒪 h𝒪 L (n : ℤ) :=
  eqToIso (AlgebraicGeometry.SheafOfModules.tensorPow_natCast 𝒪 h𝒪 L n).symm ≪≫
    (DCAG.PowerFamilyBridge.natIso 𝒪 h𝒪 L n).symm

end DCAG.SectionRingProjTheta
