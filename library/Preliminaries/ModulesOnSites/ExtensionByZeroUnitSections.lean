/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroUnitSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel

/-!
# Morphisms from the extension by zero of the structure sheaf

Let `(C, O)` be a ringed site and `U` an object of `C`. Then `Hom(j_{U!} O_U, F) = F(U)` for a sheaf
of `O`-modules `F`.

## Main definitions

* `DCAG.Sites.ExtensionByZero.extensionByZeroUnitHomEquiv`: this bijection.

## Main results

* `DCAG.Sites.ExtensionByZero.extensionByZeroUnitHomEquiv_naturality`: it is natural in `F`.

## References

* [Stacks Project, Tag 0G1V](https://stacks.math.columbia.edu/tag/0G1V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sites.ExtensionByZero

universe w v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  (R : Sheaf J RingCat.{w}) (U : C)
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(SheafOfModules.pushforward.{w} (F := Over.forget U)
    (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).IsRightAdjoint]

/-- The morphisms `j_{U!} O_U ⟶ F` are the sections of `F` over `U`. -/
@[stacks 0G1V]
noncomputable def extensionByZeroUnitHomEquiv (F : SheafOfModules.{w} R) :
    ((SheafOfModules.pullback.{w} (F := Over.forget U)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).obj
        (SheafOfModules.unit (R.over U)) ⟶ F) ≃
      (F.val.obj (op U) : Type w) :=
  ((SheafOfModules.pullbackPushforwardAdjunction.{w} (F := Over.forget U)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).homEquiv
      (SheafOfModules.unit (R.over U)) F).trans
    ((F.over U).unitHomEquiv.trans
      (DCAG.SheafOfModules.FiniteTypeKernel.sectionsOverEquiv F U))

omit [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The bijection `Hom(j_{U!} O_U, F) ≃ F(U)` is natural in `F`. -/
@[stacks 0G1V "naturality"]
theorem extensionByZeroUnitHomEquiv_naturality {F G : SheafOfModules.{w} R}
    (f : (SheafOfModules.pullback.{w} (F := Over.forget U)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).obj
        (SheafOfModules.unit (R.over U)) ⟶ F)
    (g : F ⟶ G) :
    extensionByZeroUnitHomEquiv J R U G (f ≫ g) =
      ((SheafOfModules.evaluation R (op U)).map g)
        (extensionByZeroUnitHomEquiv J R U F f) := by
  change ((G.over U).unitHomEquiv
      ((SheafOfModules.pullbackPushforwardAdjunction.{w} (F := Over.forget U)
        (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).homEquiv
          (SheafOfModules.unit (R.over U)) G (f ≫ g))).val (op (Over.mk (𝟙 U))) =
    ((SheafOfModules.evaluation R (op U)).map g)
      (((F.over U).unitHomEquiv
        ((SheafOfModules.pullbackPushforwardAdjunction.{w} (F := Over.forget U)
          (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).homEquiv
            (SheafOfModules.unit (R.over U)) F f)).val (op (Over.mk (𝟙 U))))
  rfl

end DCAG.Sites.ExtensionByZero
