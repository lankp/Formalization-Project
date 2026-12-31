/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LowerShriekOverMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LowerShriek
public import Preliminaries.ModulesOnSites.Sheaf.LowerShriekForgetLocalized

/-!
# Composition with a morphism is an equivalence on slices
-/

@[expose] public noncomputable section

open CategoryTheory

universe r v v₁ u₁

namespace DCAG.SheafOfModules

/-- The functor `C/T ⥤ C/S` of `f : T ⟶ S` is an equivalence on all slices. -/
theorem isEquivalence_overPost_overMap {C : Type u₁} [Category.{v₁} C] {T S : C} (f : T ⟶ S)
    (x : Over T) : (Over.post (X := x) (Over.map f)).IsEquivalence := by
  have : (Over.post (X := (Over.map f).obj x) (Over.forget S)).IsEquivalence :=
    isEquivalence_overPost_overForget S _
  have : (Over.post (X := x) (Over.map f) ⋙
      Over.post (X := (Over.map f).obj x) (Over.forget S)).IsEquivalence := by
    have h : Over.post (X := x) (Over.map f) ⋙
        Over.post (X := (Over.map f).obj x) (Over.forget S) =
        Over.post (X := x) (Over.forget T) := rfl
    rw [h]
    exact isEquivalence_overPost_overForget T x
  exact Functor.isEquivalence_of_comp_right _
    (Over.post (X := (Over.map f).obj x) (Over.forget S))

end DCAG.SheafOfModules
