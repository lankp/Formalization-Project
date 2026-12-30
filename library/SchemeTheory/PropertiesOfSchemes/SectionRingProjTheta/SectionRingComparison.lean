/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRingProjTheta/SectionRingComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.PowerFamilyBridge.Basic
public import Preliminaries.SheavesOfModules.SectionRingGeometric.GlobalSections
public import Preliminaries.SheavesOfModules.InvertibleAndOperators.SectionRing
public import Preliminaries.CommutativeAlgebra.DirectSum.ExternalGrading
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAvoidance.Basic
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.DegreeZeroLocalizationLift
public import Preliminaries.ModulesOnSites.Sheaf.NonvanishingSections.TensorRestriction
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.NonvanishingSections.LocalizationMap
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# The two section rings of an invertible sheaf of modules have the same graded carrier

For an invertible sheaf of modules `L`, the graded ring `Γ_*(X, L) = ⨁_{n ≥ 0} Γ(X, L^{⊗ n})` of
[Stacks, Tag 01CV] has two realisations:

* `DCAG.GradedSections.sectionRing L = ⨁_{n ≥ 0} (𝟙_ C ⟶ L^{⊗ n})`, on morphisms out of the
  monoidal unit and the iterated tensor products `CategoryTheory.MonoidalCategory.tensorPow`;
* `DCAG.SheafOfModules.sectionRing O hO L = ⨁_{n ≥ 0} Γ(L^{⊗ n}, ⊤_C)`, on sections over the
  terminal object of the site and the tensor powers
  `DCAG.SheafOfModules.TensorPower.tensorPower` of [Stacks, Tag 01CU].

This file constructs an isomorphism of graded additive groups between them.

## Main definitions

* `DCAG.SectionRingProjTheta.powIso`: the degreewise comparison of the two tensor-power
  families in nonnegative degree, `L^{⊗ n}` in the `natTensorPow` spelling against `L^{⊗ n}` in
  the `tensorPower` spelling.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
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
  [AlgebraicGeometry.SheafOfModules.IsInvertible 𝒪 h𝒪 L]

/-- The degreewise comparison of the two tensor-power families, in the nonnegative degree the
section ring is graded over. -/
def powIso (n : ℕ) :
    MonoidalCategory.tensorPow L n ≅
      DCAG.SheafOfModules.TensorPower.tensorPower 𝒪 h𝒪 L (n : ℤ) :=
  eqToIso (AlgebraicGeometry.SheafOfModules.tensorPow_natCast 𝒪 h𝒪 L n).symm ≪≫
    (DCAG.PowerFamilyBridge.natIso 𝒪 h𝒪 L n).symm

/-! ### Schemes -/

section Scheme

open AlgebraicGeometry

attribute [local instance] DCAG.SheafInternalHom.schemeMonoidalCategory

variable {X : Scheme.{u}} (M : X.Modules) [DCAG.Ample.IsInvertibleModule X M]

/-- An invertible `𝒪_X`-module is invertible in the sense of [Stacks, Tag 01CU], by
`DCAG.PowerFamilyBridge.instIsInvertible`. -/
local instance schemeStacksIsInvertible :
    DCAG.SheafOfModules.IsInvertible X.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) M :=
  DCAG.PowerFamilyBridge.instIsInvertible X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) M

end Scheme

end DCAG.SectionRingProjTheta

end
