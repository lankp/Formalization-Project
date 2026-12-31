/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GlobalSectionSmul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.Ring.Limits

/-!
# Multiplication by a global section

Let `R` be a sheaf of commutative rings on a site.

## Main definitions

* `DCAG.SheafOfModules.globalSectionToEnd`: the endomorphism of the identity functor of sheaves of
  `R`-modules of a global section of `R`.
* `DCAG.SheafOfModules.terminalSectionToEnd`: the same for a section over a terminal object.

## References

* [Stacks Project, Tag 0H39](https://stacks.math.columbia.edu/tag/0H39)
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe v u w m

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{w}) [∀ U, IsMulCommutative (R.obj.obj U)]

open scoped IsMulCommutative

/-- Multiplication by a compatible family of local sections, on every sheaf of modules. -/
def globalSectionToEnd (f : (R.obj ⋙ forget RingCat).sections) :
    End (𝟭 (_root_.SheafOfModules.{m} R)) :=
  .of
    { app M := ⟨{
        app U := ModuleCat.ofHom (LinearMap.lsmul (R.obj.obj U) (M.val.obj U) (f.val U))
        naturality := by
          intro U V i; ext x
          change f.val V • M.val.map i x = M.val.map i (f.val U • x)
          rw [M.val.map_smul]
          exact congrArg (fun r => r • M.val.map i x) (f.property i).symm }⟩
      naturality M N g := by
        ext U x; exact (g.val.app U).hom.map_smul (f.val U) x |>.symm }

/-- On local sections, the natural endomorphism is scalar multiplication. -/
@[simp] theorem globalSectionToEnd_apply
    (f : (R.obj ⋙ forget RingCat).sections)
    (M : _root_.SheafOfModules.{m} R) (U : Cᵒᵖ) (x : M.val.obj U) :
    ((globalSectionToEnd R f).asHom.app M).val.app U x = f.val U • x := rfl

/-- Restrict a section over a terminal object to a compatible family of local sections. -/
def terminalSection (T : C) (hT : IsTerminal T) (f : R.obj.obj (op T)) :
    (R.obj ⋙ forget RingCat).sections where
  val U := R.obj.map (hT.from U.unop).op f
  property {U V} i := by
    change R.obj.map i (R.obj.map (hT.from U.unop).op f) = _
    rw [← RingCat.comp_apply, ← R.obj.map_comp]
    congr 3; exact Quiver.Hom.unop_inj (hT.hom_ext _ _)

/-- Multiplication by a section over a terminal object. On a ringed space, take `T = ⊤` and
`f ∈ Γ(X, 𝒪_X)`. -/
def terminalSectionToEnd (T : C) (hT : IsTerminal T) (f : R.obj.obj (op T)) :
    End (𝟭 (_root_.SheafOfModules.{m} R)) :=
  globalSectionToEnd R (terminalSection R T hT f)

/-- The scalar acting on sections over `U` is the restriction to `U` of the global scalar. -/
@[simp] theorem terminalSectionToEnd_apply
    (T : C) (hT : IsTerminal T) (f : R.obj.obj (op T))
    (M : _root_.SheafOfModules.{m} R) (U : Cᵒᵖ) (x : M.val.obj U) :
    ((terminalSectionToEnd R T hT f).asHom.app M).val.app U x =
      R.obj.map (hT.from U.unop).op f • x := rfl

end DCAG.SheafOfModules
