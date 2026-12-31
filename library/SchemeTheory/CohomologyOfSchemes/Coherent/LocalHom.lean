/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/LocalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.Tactic.IntervalCases
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk

/-!
# The internal Hom as a sheaf Hom

For modules `F`, `G` on a ringed space the internal Hom is a sheaf whose sections over `U` are the
homomorphisms `F|_U ⟶ G|_U`.

## Main definitions

* `internalSheafHom`: the internal Hom with this description of its sections.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01CM
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.SheafOfModules.SheafHomStalk

/-- The internal Hom of two modules on a ringed space, as a sheaf with sections `Hom(F|_U, G|_U)`
over `U`. -/
noncomputable def internalSheafHom
    (X : TopCat.{u}) (Rc : TopCat.Sheaf CommRingCat.{u} X)
    (F G : SheafOfModules.{u} (structureSheaf Rc)) : SheafHom Rc F G where
  obj :=
    { val := internalHom Rc.obj F.val G.val
      isSheaf := internalHom_isSheaf Rc.obj F.val G.val G.isSheaf }
  sectionsEquiv U := by
    change ((restrFun Rc.obj U).obj F.val ⟶
      (restrFun Rc.obj U).obj G.val) ≃+ (F.over U ⟶ G.over U)
    let e : (F.over U ⟶ G.over U) ≃
        ((restrFun Rc.obj U).obj F.val ⟶ (restrFun Rc.obj U).obj G.val) :=
      (SheafOfModules.fullyFaithfulForget ((structureSheaf Rc).over U)).homEquiv
        (X := F.over U) (Y := G.over U)
    exact
      { toFun := e.symm
        invFun := e
        left_inv := e.apply_symm_apply
        right_inv := e.symm_apply_apply
        map_add' := by
          intro f g
          apply e.injective
          simp only [Equiv.apply_symm_apply]
          rfl }
  restrict_natural := by
    intro U V hVU s W hWV m
    change ((homRestr Rc.obj F.val G.val (homOfLE hVU) s).app
      (op (Over.mk (homOfLE hWV)))) m = _
    rfl
  smul_natural := by
    intro U r s W hWU m
    change ((smulHom Rc.obj F.val G.val U r s).app
      (op (Over.mk (homOfLE hWU)))) m = _
    rfl

end DCAG.SheafOfModules.SheafHomStalk
