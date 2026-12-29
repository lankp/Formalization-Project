/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedForgetColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.Tags.StacksAttribute

/-!
# Forgetting the differential of a differential graded module commutes with colimits

Let `R` be a sheaf of rings on a site and let `A` be a sheaf of differential graded
`R`-algebras, i.e. a cochain complex `A.complex` of sheaves of modules together with an
`R`-bilinear, restriction-compatible multiplication, a global unit in degree `0`, and the signed
Leibniz rule. A right differential graded `A`-module is a cochain complex with a compatible
right action, and `SheafOfModules.forgetToGradedModule A` sends it to the right graded module
over `A.toGradedAlgebra` obtained by forgetting the differential.

This file proves that this functor commutes with all colimits, by exhibiting it as a **left**
adjoint: its right adjoint sends a graded module `N` to the *cofree* differential graded module
on `N`, which is `Nⁿ ⊕ Nⁿ⁺¹` in degree `n` with differential `(x, y) ↦ (y, 0)`.

## Main definitions

* `SheafOfModules.forgetToGradedModule` forgets the differential of a right differential graded
  module, landing in the category `SheafOfModules.GradedModule` of right graded modules.
* `SheafOfModules.castHom` transports sections along an equality of degrees.

## References

* [Stacks Project, Tag 0FRJ](https://stacks.math.columbia.edu/tag/0FRJ)
* [Stacks Project, Tag 0FRF](https://stacks.math.columbia.edu/tag/0FRF)
* [Stacks Project, Tag 0FRI](https://stacks.math.columbia.edu/tag/0FRI)
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe t a m v u s₁ s₂
namespace SheafOfModules
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- Sheaves of modules have binary products. -/
instance hasBinProd : HasBinaryProducts (SheafOfModules.{m} R) := inferInstance
/-- Sheaves of modules have binary biproducts. -/
instance hasBinBiprod : HasBinaryBiproducts (SheafOfModules.{m} R) :=
  HasBinaryBiproducts.of_hasBinaryProducts

end SheafOfModules

namespace SheafOfModules

/-- Transport a term along an equality of indices. -/
abbrev gradedCast {ι : Type*} (X : ι → Type*) {i j : ι} (h : i = j) : X i → X j := h ▸ id

end SheafOfModules

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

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

namespace Cofree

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

end Cofree

end SheafOfModules
