/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardBaseChange/MulIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.ModuleLimits.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.PicardBaseChange.InversePairing
public import Preliminaries.SheavesOfModules.PullbackTensor.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.LimitsOfSchemes.Invertible

/-!
# The product of an invertible module with its inverse

For an invertible module `L` the product `L ⊗ L^{⊗ -1} ⟶ 𝒪` is an isomorphism.

## Main definitions

* `DCAG.SheafOfModules.Invertible.tensorPowerModule`: the tensor powers of an invertible module on a
  scheme, as objects of `X.Modules`.
* `DCAG.SheafOfModules.Invertible.mulNegOneIso`: the isomorphism `L ⊗ L^{⊗ -1} ≅ 𝒪`.

## Main results

* `DCAG.SheafOfModules.Invertible.toSheafify_tensorProductLeftUnitor`: the isomorphism `𝒪 ⊗ M ≅ M`
  takes `1 ⊗ m` to `m`.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0CDX](https://stacks.math.columbia.edu/tag/0CDX)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite TensorProduct AlgebraicGeometry PresheafOfModules
open DCAG.SheafOfModules (unitOne)
open DCAG.SheafOfModules (IsInvertible)

universe v u w

namespace DCAG.SheafOfModules.Invertible

/-- The `n`-th tensor power of an invertible module `L` on a scheme `X`, for an integer `n`. It is
an abbreviation with values in `X.Modules`, so that the module structure of its sections is found.
-/
abbrev tensorPowerModule {X : Scheme.{u}} (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L] (n : ℤ) : X.Modules :=
  DCAG.SheafOfModules.TensorPower.tensorPower X.presheaf X.ringCatSheaf.property L n

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules

/-- The isomorphism `𝒪 ⊗ M ≅ M` takes the product of the section `1` with a section `m` to `m`. -/
theorem toSheafify_tensorProductLeftUnitor
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) (U :
      Cᵒᵖ) (m : M.val.obj U) :
    Hom.app (tensorProductLeftUnitor O hO M).hom.val U
        (Hom.app ((structureSheafificationAdjunction O hO).unit.app
          ((PresheafOfModules.tensorObj (O := O)
            ((SheafOfModules.unit
              (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)).val)
            (M.val)))) U
          (unitOne U ⊗ₜ m)) = m := by
  have leftUnitorApp : ∀ {R : CommRingCat.{w}} (N : ModuleCat.{w} R) (z : N),
      ConcreteCategory.hom (MonoidalCategory.leftUnitor N).hom ((1 : R) ⊗ₜ[R] z) = z :=
    fun N z ↦ (ModuleCat.MonoidalCategory.leftUnitor_hom_apply 1 z).trans (one_smul _ z)
  have key : (structureSheafificationAdjunction O hO).unit.app
        ((PresheafOfModules.tensorObj (O := O)
          ((SheafOfModules.unit
            (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)).val)
          (M.val))) ≫
        (tensorProductLeftUnitor O hO M).hom.val = (λ_ M.val).hom :=
    ((structureSheafificationAdjunction O hO).unit_comp_map_eq_iff
      (tensorProductLeftUnitor O hO M).hom (λ_ M.val).hom).mpr rfl
  exact (PresheafOfModules.hom_congr_apply key U (unitOne U ⊗ₜ m)).trans (leftUnitorApp _ m)

/-- The product `L ⊗ L^{⊗ -1} ≅ 𝒪`: the isomorphism `L^{⊗ 1} ⊗ L^{⊗ -1} ≅ 𝒪` composed with
`L ≅ L^{⊗ 1}`. -/
def mulNegOneIso (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
  O hO))
    [_root_.DCAG.SheafOfModules.IsInvertible O hO L] :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        (L)).obj ((DCAG.SheafOfModules.TensorPower.tensorPower O hO L (-1)))) ≅
      SheafOfModules.unit (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  tensorProductIso O hO (DCAG.SheafOfModules.TensorPower.tensorPowerOneIso O hO L).symm (Iso.refl _)
    ≪≫
    tensorPowerMulIsoNegOne O hO L

end DCAG.SheafOfModules.Invertible

end
