/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/BaseRingLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Center.Linear
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul

/-!
# Sheaves of modules as a linear category
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u w m

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{w}) [∀ U, IsMulCommutative (R.obj.obj U)]

/-- The ring homomorphism from the sections of `R` over a terminal object to the centre of the
category of sheaves of `R`-modules, multiplication by the section. -/
def terminalSectionRingHom (T : C) (hT : IsTerminal T) :
    R.obj.obj (op T) →+* CatCenter (_root_.SheafOfModules.{m} R) where
  toFun f := terminalSectionToEnd R T hT f
  map_one' := by
    ext M U x
    change R.obj.map (hT.from U.unop).op (1 : R.obj.obj (op T)) • x = x
    rw [map_one, one_smul]
  map_mul' a b := by
    ext M U x
    rw [CatCenter.mul_app]
    change R.obj.map (hT.from U.unop).op (a * b) • x =
      R.obj.map (hT.from U.unop).op b • R.obj.map (hT.from U.unop).op a • x
    rw [map_mul, mul_comm', mul_smul]
  map_zero' := by
    ext M U x
    change R.obj.map (hT.from U.unop).op (0 : R.obj.obj (op T)) • x = 0
    rw [map_zero, zero_smul]
  map_add' a b := by
    ext M U x
    change R.obj.map (hT.from U.unop).op (a + b) • x =
      R.obj.map (hT.from U.unop).op a • x + R.obj.map (hT.from U.unop).op b • x
    rw [map_add, add_smul]

/-- `terminalSectionRingHom` takes a section to multiplication by it. -/
@[simp] theorem terminalSectionRingHom_apply (T : C) (hT : IsTerminal T)
    (f : R.obj.obj (op T)) :
    terminalSectionRingHom.{v, u, w, m} R T hT f = terminalSectionToEnd R T hT f := rfl

variable (A : Type*) [Ring A]

/-- A ring homomorphism from `A` to the sections of `R` over a terminal object makes sheaves of
`R`-modules an `A`-linear category. -/
@[instance_reducible]
def linearOfTerminalSection (T : C) (hT : IsTerminal T) (φ : A →+* R.obj.obj (op T)) :
    Linear A (_root_.SheafOfModules.{m} R) :=
  Linear.ofRingMorphism ((terminalSectionRingHom R T hT).comp φ)

/-- The morphism `a • g` takes a section `x` to the restriction of `φ(a)` times `g(x)`. -/
theorem smul_val_app (T : C) (hT : IsTerminal T) (φ : A →+* R.obj.obj (op T))
    {M N : _root_.SheafOfModules.{m} R} (a : A) (g : M ⟶ N) (U : Cᵒᵖ) (x : M.val.obj U) :
    letI := linearOfTerminalSection R A T hT φ
    (a • g).val.app U x = R.obj.map (hT.from U.unop).op (φ a) • g.val.app U x :=
  (g.val.app U).hom.map_smul _ x

/-- The morphism `a • g` over a terminal object takes `x` to `φ(a)` times `g(x)`. -/
theorem smul_val_app_terminal (T : C) (hT : IsTerminal T) (φ : A →+* R.obj.obj (op T))
    {M N : _root_.SheafOfModules.{m} R} (a : A) (g : M ⟶ N) (x : M.val.obj (op T)) :
    letI := linearOfTerminalSection R A T hT φ
    (a • g).val.app (op T) x = φ a • g.val.app (op T) x := by
  refine (smul_val_app R A T hT φ a g (op T) x).trans ?_
  have h : R.obj.map (hT.from T).op = 𝟙 _ :=
    (congrArg (fun t ↦ R.obj.map (Quiver.Hom.op t)) (hT.hom_ext _ (𝟙 T))).trans (R.obj.map_id _)
  exact congrArg (· • g.val.app (op T) x) (ConcreteCategory.congr_hom h (φ a))

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Scheme

open TopologicalSpace

/-- The rings of sections of the structure sheaf of a scheme are commutative, in the unbundled
form that `DCAG.SheafOfModules.globalSectionToEnd` asks for. -/
instance isMulCommutative_ringCatSheaf (X : Scheme.{u}) (U : (Opens X)ᵒᵖ) :
    IsMulCommutative (X.ringCatSheaf.obj.obj U) :=
  inferInstanceAs (IsMulCommutative (X.presheaf.obj U))

/-- A ring homomorphism from `A` to `Γ(X, 𝒪_X)` makes modules on `X` an `A`-linear category. -/
@[instance_reducible]
def linearOfRingHom (X : Scheme.{u}) (A : Type u) [Ring A] (φ : A →+* Γ(X, ⊤)) :
    Linear A (SheafOfModules.{m} X.ringCatSheaf) :=
  DCAG.SheafOfModules.linearOfTerminalSection X.ringCatSheaf A ⊤ isTerminalTop φ

/-- The morphism `a • g` takes a global section `x` to `φ(a) • g(x)`. -/
theorem smul_val_app_top (X : Scheme.{u}) (A : Type u) [Ring A] (φ : A →+* Γ(X, ⊤))
    {M N : SheafOfModules.{m} X.ringCatSheaf} (a : A) (g : M ⟶ N) (x : M.val.obj (op ⊤)) :
    letI := linearOfRingHom.{u, m} X A φ
    (a • g).val.app (op ⊤) x =
      (show X.ringCatSheaf.obj.obj (op ⊤) from φ a) • g.val.app (op ⊤) x :=
  DCAG.SheafOfModules.smul_val_app_terminal X.ringCatSheaf A ⊤ isTerminalTop φ a g x

end AlgebraicGeometry.Scheme
