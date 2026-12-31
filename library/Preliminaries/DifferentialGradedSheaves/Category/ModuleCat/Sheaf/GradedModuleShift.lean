/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedForgetRightAdjoint.lean, with parts of
GradedForgetColimits.lean, GradedGrothendieck.lean, FreeGradedModule.lean and
GradedRelativeTensorUnitor.lean in the same folder
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; the five parts are one module.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits

/-!
# Shifts of graded modules over a sheaf of graded algebras

Let `A` be a sheaf of graded algebras on a site and let `N` be a right graded `A`-module. The shift
`N[k]` has `Nⁿ⁺ᵏ` in degree `n` and the action of `N`. The pieces of a graded module in equal
degrees are compared by maps on sections and by morphisms of sheaves of modules.

## Main definitions

* `SheafOfModules.castHom`: the map from the sections of `Xⁱ` to those of `Xʲ` for `i = j`
* `SheafOfModules.degCastHom`: the morphism `Xⁱ ⟶ Xʲ` for `i = j`
* `SheafOfModules.GradedModule.shift`: the shift `N[k]`

## References

* [Stacks Project, Tag 0FQZ](https://stacks.math.columbia.edu/tag/0FQZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe t a m v u w₁

namespace SheafOfModules

/-- Transport of an element along an equality of indices. -/
abbrev gradedCast {ι : Type*} (X : ι → Type*) {i j : ι} (h : i = j) : X i → X j := h ▸ id

section GradedCast

variable {ι : Type*} {Y : ι → Type*}

/-- A transport commutes with a family of maps indexed by the same index type. -/
theorem gradedCast_dependent {Z : ι → Type*} (g : ∀ k, Y k → Z k) {i j : ι} (h : i = j)
    (y : Y i) : g j (gradedCast Y h y) = gradedCast Z h (g i y) := by
  subst h
  rfl

end GradedCast

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- Sheaves of modules have binary biproducts. -/
instance hasBinBiprod : HasBinaryBiproducts (SheafOfModules.{m} R) :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- Transport of sections along an equality of degrees, as an additive map. -/
def castHom (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) (U : Cᵒᵖ) :
    (X i).val.obj U →+ (X j).val.obj U := by subst h; exact AddMonoidHom.id _

/-- Transport along an equality of degrees is linear over the sheaf of rings. -/
theorem castHom_smul (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) (U : Cᵒᵖ)
    (r : R.obj.obj U) (x : (X i).val.obj U) :
    castHom X h U (r • x) = r • castHom X h U x := by subst h; rfl

/-- Transport along an equality of degrees commutes with restriction. -/
theorem castHom_naturality (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) {U V : Cᵒᵖ}
    (g : U ⟶ V) (x : (X i).val.obj U) :
    (X j).val.map g (castHom X h U x) = castHom X h V ((X i).val.map g x) := by subst h; rfl

/-- Transport along `rfl` is the identity. -/
theorem castHom_rfl (X : ℤ → SheafOfModules.{m} R) {i : ℤ} (U : Cᵒᵖ)
    (x : (X i).val.obj U) : castHom X (rfl : i = i) U x = x := rfl

/-- A transported section is heterogeneously equal to the section it came from. -/
theorem heq_castHom (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) (U : Cᵒᵖ)
    (x : (X i).val.obj U) : HEq (castHom X h U x) x := by subst h; rfl

/-- Transport along two equalities of degrees is transport along their composite. -/
theorem castHom_castHom (X : ℤ → SheafOfModules.{m} R) {i j k : ℤ} (h : i = j) (h' : j = k)
    (U : Cᵒᵖ) (x : (X i).val.obj U) :
    castHom X h' U (castHom X h U x) = castHom X (h.trans h') U x := by
  subst h; subst h'; rfl

/-- Heterogeneously equal sections transported into a common degree are equal. -/
theorem castHom_eq_castHom {X : ℤ → SheafOfModules.{m} R} {i i' k : ℤ} (h : i = k) (h' : i' = k)
    (U : Cᵒᵖ) {x : (X i).val.obj U} {y : (X i').val.obj U} (hxy : HEq x y) :
    castHom X h U x = castHom X h' U y :=
  eq_of_heq ((heq_castHom X h U x).trans (hxy.trans (heq_castHom X h' U y).symm))

/-- Transporting the module argument of the action along an equality of degrees. -/
theorem smul_castHom_left {A' : GradedAlgebra.{t, a} R} (N : GradedModule.{t, a, m} A')
    {n n' i : ℤ} (h : n = n') (U : Cᵒᵖ) (x : (N.piece n).val.obj U)
    (y : (A'.piece i).val.obj U) :
    N.smul n' i U (castHom N.piece h U x) y
      = castHom N.piece (by rw [h]) U (N.smul n i U x y) := by
  subst h; rfl

/-- Transporting the algebra argument of the action along an equality of degrees. -/
theorem smul_castHom_right {A' : GradedAlgebra.{t, a} R} (N : GradedModule.{t, a, m} A')
    {n i i' : ℤ} (h : i = i') (U : Cᵒᵖ) (x : (N.piece n).val.obj U)
    (y : (A'.piece i).val.obj U) :
    N.smul n i' U x (castHom A'.piece h U y)
      = castHom N.piece (by rw [h]) U (N.smul n i U x y) := by
  subst h; rfl

/-- Transport of a sheaf of modules along an equality of degrees. -/
def degCastHom (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) : X i ⟶ X j := by
  subst h
  exact 𝟙 _

/-- Transport along a reflexive equality of degrees is the identity. -/
@[simp] theorem degCastHom_rfl (X : ℤ → SheafOfModules.{m} R) (i : ℤ) :
    degCastHom X (rfl : i = i) = 𝟙 _ := rfl

/-- Transport along an equality of degrees is an isomorphism. -/
instance isIso_degCastHom (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) :
    IsIso (degCastHom X h) := by
  subst h
  rw [degCastHom_rfl]
  infer_instance

/-- The composite of two transports of degree is the transport along the composite equality. -/
@[reassoc]
theorem degCastHom_comp_degCastHom (X : ℤ → SheafOfModules.{m} R) {i j k : ℤ} (h : i = j)
    (h' : j = k) : degCastHom X h ≫ degCastHom X h' = degCastHom X (h.trans h') := by
  subst h h'
  rw [degCastHom_rfl, Category.id_comp]

/-- Transport along an equality of degrees, read on sections. -/
theorem degCastHom_val_app (X : ℤ → SheafOfModules.{m} R) {i j : ℤ} (h : i = j) (U : Cᵒᵖ)
    (x : (X i).val.obj U) : (degCastHom X h).val.app U x = castHom X h U x := by
  subst h; rfl

/-- Transport along an equality of degrees commutes with a homomorphism of graded modules. -/
theorem GradedModule.app_castHom {A' : GradedAlgebra.{t, a} R}
    {M N : GradedModule.{t, a, w₁} A'} (φ : GradedModule.Hom M N) {k k' : ℤ} (h : k = k')
    (U : Cᵒᵖ) (x : (M.piece k).val.obj U) :
    (φ.app k').val.app U (castHom M.piece h U x) =
      castHom N.piece h U ((φ.app k).val.app U x) := by
  subst h; rfl

namespace GradedModule

variable {A' : GradedAlgebra.{t, a} R}

/-- Every homogeneous component of the zero morphism is zero. -/
@[simp] theorem Hom.zero_app (M N : GradedModule.{t, a, m} A') (n : ℤ) :
    (0 : M ⟶ N).app n = 0 := rfl

/-- The homogeneous components of a composite are the composites of the components. -/
@[simp] theorem comp_app {M N P : GradedModule.{t, a, m} A'} (f : M ⟶ N) (g : N ⟶ P)
    (n : ℤ) : (f ≫ g).app n = f.app n ≫ g.app n := rfl

/-- Every homogeneous component of the identity is the identity. -/
@[simp] theorem id_app (M : GradedModule.{t, a, m} A') (n : ℤ) :
    (𝟙 M : M ⟶ M).app n = 𝟙 (M.piece n) := rfl

/-- The shift of a right graded module: the degree-`n` piece of `N.shift k` is the degree
`n + k` piece of `N`, with the same action. -/
@[implicit_reducible]
def shift (N : GradedModule.{t, a, m} A') (k : ℤ) : GradedModule.{t, a, m} A' where
  piece n := N.piece (n + k)
  smul n i U :=
    AddMonoidHom.mk'
      (fun x ↦ (castHom N.piece (by lia : n + k + i = n + i + k) U).comp
        (N.smul (n + k) i U x))
      (fun x y ↦ AddMonoidHom.ext fun z ↦ by
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add])
  smul_smul_left n i U r x y := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, N.smul_smul_left, castHom_smul]
  smul_smul_right n i U r x y := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, N.smul_smul_right, castHom_smul]
  smul_naturality n i {U V} f x y := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, castHom_naturality,
      N.smul_naturality]
    rfl
  smul_mul n i j U x y z := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, smul_castHom_left,
      castHom_castHom]
    refine ((heq_castHom _ _ _ _).trans ?_).trans (heq_castHom _ _ _ _).symm
    exact N.smul_mul (n + k) i j U x y z
  smul_one n U x := by
    simp only [AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply]
    exact (heq_castHom _ _ _ _).trans (N.smul_one (n + k) U x)

/-- The degree-`n` piece of `N.shift k` is the degree-`n + k` piece of `N`. -/
@[simp] theorem shift_piece (N : GradedModule.{t, a, m} A') (k n : ℤ) :
    (N.shift k).piece n = N.piece (n + k) := rfl

end GradedModule

end SheafOfModules
