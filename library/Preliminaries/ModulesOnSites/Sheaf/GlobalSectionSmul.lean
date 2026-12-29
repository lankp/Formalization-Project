/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GlobalSectionSmul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Multiplication by a global section, as an endomorphism of the identity functor

Let `R` be a sheaf of rings on a site whose rings of sections are commutative. A compatible
family of local sections of `R` — an element of `(R.obj ⋙ forget RingCat).sections` — acts on
every sheaf of `R`-modules by multiplication, naturally in the module, hence defines an
endomorphism of the identity functor of `SheafOfModules R`. For a site with a terminal object
`T`, in particular for the site of opens of a topological space with `T = ⊤`, a single section
`f ∈ R(T)` restricts to such a compatible family and therefore acts in the same way.

This is the form in which multiplication by a global section is consumed by the inverse-system
results of Stacks 0H39 and 0BLB, which are stated for an arbitrary
`f : End (𝟭 (SheafOfModules R))`.

## Main definitions

* `DCAG.SheafOfModules.globalSectionToEnd`: multiplication by a compatible family of
  sections, as an endomorphism of the identity functor.
* `DCAG.SheafOfModules.terminalSection`: the compatible family obtained by restricting a
  section over a terminal object.
* `DCAG.SheafOfModules.terminalSectionToEnd`: multiplication by a section over a terminal
  object.

## Main results

* `DCAG.SheafOfModules.globalSectionToEnd_apply` and `terminalSectionToEnd_apply`: on local
  sections the endomorphism is scalar multiplication by the corresponding local scalar.

## Implementation notes

Commutativity of the rings of sections is assumed in the form `∀ U, IsMulCommutative
(R.obj.obj U)`, which is what makes multiplication by a section `R.obj X`-linear and hence a
morphism of sheaves of modules. The module universe is independent of the universes of the
site and of the sheaf of rings.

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

/-- Multiplication by a compatible family of local sections, on every sheaf of modules. The
commutativity assumption expresses that the structure sheaf is a sheaf of commutative
rings. -/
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
