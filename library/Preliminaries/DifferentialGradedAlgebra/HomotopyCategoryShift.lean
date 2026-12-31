/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DGA/HomotopyCategoryShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Quotient.Preadditive
public import Mathlib.CategoryTheory.Shift.Quotient
public import Preliminaries.DifferentialGradedAlgebra.Module.HasShift
public import Preliminaries.DifferentialGradedAlgebra.Module.Product
public import Preliminaries.DifferentialGradedAlgebra.Module.HomotopyCategory

/-!
# The additive structure and the shift of the homotopy category of differential graded modules

Homotopies between homomorphisms of right differential graded `A`-modules can be added and shifted.
So the homotopy category of these modules is preadditive, has a zero object, and has a shift by `ℤ`
with additive shift functors.

## Main definitions

* `DifferentialGradedModule.Homotopy.add`: the sum of two homotopies.
* `DifferentialGradedModule.Homotopy.shift`: the shift of a homotopy.
* `DifferentialGradedModule.quotientShiftIso`: the class of `M[k]` is the shift of the class of `M`.

## References

* [Stacks Project, Tag 09JQ](https://stacks.math.columbia.edu/tag/09JQ)
-/

@[expose] public section

open CategoryTheory Limits

namespace DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}

section Homotopies

variable {M N : DifferentialGradedModule.{u, v, w} A}

/-- The sum of a homotopy from `f₁` to `f₂` and one from `g₁` to `g₂`, a homotopy from `f₁ + g₁` to
`f₂ + g₂`. -/
def Homotopy.add {f₁ f₂ g₁ g₂ : Hom M N} (h : Homotopy f₁ f₂) (h' : Homotopy g₁ g₂) :
    Homotopy (f₁ + g₁) (f₂ + g₂) where
  toLinearMap := h.toLinearMap + h'.toLinearMap
  map_grading n x hx :=
    (N.grading (n - 1)).add_mem (h.map_grading n x hx) (h'.map_grading n x hx)
  homotopy_eq x := by
    have hx := h.homotopy_eq x
    have hx' := h'.homotopy_eq x
    simp only [Hom.hom_add_toFun, LinearMap.add_apply, map_add]
    rw [show f₁.toFun x + g₁.toFun x - (f₂.toFun x + g₂.toFun x) =
      (f₁.toFun x - f₂.toFun x) + (g₁.toFun x - g₂.toFun x) by abel, hx, hx']
    abel

/-- The shift of a homotopy `h` by `k`, with the underlying map `(-1)^k h`. -/
def Homotopy.shift {f g : Hom M N} (h : Homotopy f g) (k : ℤ) :
    Homotopy (shiftMap f k) (shiftMap g k) where
  toLinearMap := k.negOnePow • h.toLinearMap
  map_grading n x hx := by
    have hx' : h.toLinearMap x ∈ N.grading (n + k - 1) := h.map_grading (n + k) x hx
    rw [show n + k - 1 = n - 1 + k by ring] at hx'
    exact zsmul_mem hx' _
  homotopy_eq x := by
    have hsq : (k.negOnePow : ℤ) * (k.negOnePow : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    simp only [shiftMap_toFun, shift_d, LinearMap.smul_apply, Units.smul_def, map_zsmul, smul_smul,
      hsq, one_smul]
    exact h.homotopy_eq x

end Homotopies

/-- Homotopy of homomorphisms of differential graded modules is compatible with addition. -/
theorem homotopyRel_add {M N : DifferentialGradedModule.{u, v, w} A}
    (f₁ f₂ g₁ g₂ : M ⟶ N) (hf : homotopyRel.{u, v, w} A f₁ f₂)
    (hg : homotopyRel.{u, v, w} A g₁ g₂) :
    homotopyRel.{u, v, w} A (f₁ + g₁) (f₂ + g₂) :=
  ⟨hf.some.add hg.some⟩

/-- The homotopy category of differential graded modules is preadditive. -/
instance instPreadditiveHomotopyCategory :
    Preadditive (HomotopyCategory.{u, v, w} A) :=
  Quotient.preadditive _ (by
    rintro _ _ f₁ f₂ g₁ g₂ hf hg
    exact homotopyRel_add f₁ f₂ g₁ g₂ hf hg)

/-- The quotient functor to the homotopy category is additive. -/
instance instQuotientAdditive : (toHomotopyCategory.{u, v, w} A).Additive :=
  Quotient.functor_additive _ (by
    rintro _ _ f₁ f₂ g₁ g₂ hf hg
    exact homotopyRel_add f₁ f₂ g₁ g₂ hf hg)

/-- A homomorphism is zero in the homotopy category if and only if it is null-homotopic. -/
theorem toHomotopyCategory_map_eq_zero_iff {M N : DifferentialGradedModule.{u, v, w} A}
    (f : M ⟶ N) : (toHomotopyCategory A).map f = 0 ↔ Homotopic f 0 := by
  rw [← (toHomotopyCategory A).map_zero M N]
  exact toHomotopyCategory_map_eq_iff f 0

/-- The category of right differential graded `A`-modules has a zero object. -/
instance instHasZeroObject : HasZeroObject (DifferentialGradedModule.{u, v, w} A) := by
  have : HasFiniteProducts (DifferentialGradedModule.{u, v, w} A) :=
    hasFiniteProducts_of_hasProducts.{w} _
  refine IsZero.hasZeroObject (X := ⊤_ (DifferentialGradedModule.{u, v, w} A)) ?_
  rw [IsZero.iff_id_eq_zero]
  exact terminalIsTerminal.hom_ext _ _

open ZeroObject in
/-- The homotopy category of differential graded modules has a zero object. -/
instance instHasZeroObjectHomotopyCategory :
    HasZeroObject (HomotopyCategory.{u, v, w} A) :=
  ⟨(toHomotopyCategory.{u, v, w} A).obj 0, by
    rw [IsZero.iff_id_eq_zero, ← (toHomotopyCategory.{u, v, w} A).map_id, id_zero,
      Functor.map_zero]⟩

/-- Homotopy of homomorphisms of differential graded modules is compatible with the shift. -/
instance instIsCompatibleWithShift :
    (homotopyRel.{u, v, w} A).IsCompatibleWithShift ℤ :=
  ⟨fun k _ _ _ _ h ↦ ⟨h.some.shift k⟩⟩

/-- The shift by `ℤ` on the homotopy category of differential graded modules. -/
noncomputable instance instHasShiftIntHomotopyCategory :
    HasShift (HomotopyCategory.{u, v, w} A) ℤ :=
  inferInstanceAs (HasShift (CategoryTheory.Quotient (homotopyRel.{u, v, w} A)) ℤ)

/-- The quotient functor to the homotopy category commutes with the shift. -/
noncomputable instance instQuotientCommShift :
    (toHomotopyCategory.{u, v, w} A).CommShift ℤ :=
  Quotient.functor_commShift (homotopyRel.{u, v, w} A) ℤ

/-- The class of `M[k]` in the homotopy category is the shift by `k` of the class of `M`. -/
noncomputable def quotientShiftIso (M : DifferentialGradedModule.{u, v, w} A) (k : ℤ) :
    (toHomotopyCategory.{u, v, w} A).obj (shift M k) ≅
      ((toHomotopyCategory.{u, v, w} A).obj M)⟦k⟧ :=
  ((toHomotopyCategory.{u, v, w} A).commShiftIso k).app M

/-- The isomorphism between the class of `M[k]` and the shift of the class of `M` is natural in `M`.
-/
theorem quotient_map_shiftMap_comp_quotientShiftIso
    {M N : DifferentialGradedModule.{u, v, w} A} (f : M ⟶ N) (k : ℤ) :
    (toHomotopyCategory.{u, v, w} A).map (shiftMap f k) ≫ (quotientShiftIso N k).hom =
      (quotientShiftIso M k).hom ≫ ((toHomotopyCategory.{u, v, w} A).map f)⟦k⟧' :=
  ((toHomotopyCategory.{u, v, w} A).commShiftIso k).hom.naturality f

/-- The shift functors on the homotopy category of differential graded modules are additive. -/
instance instShiftFunctorHomotopyCategoryAdditive (k : ℤ) :
    (CategoryTheory.shiftFunctor (HomotopyCategory.{u, v, w} A) k).Additive := by
  have : (toHomotopyCategory.{u, v, w} A ⋙
      CategoryTheory.shiftFunctor (HomotopyCategory.{u, v, w} A) k).Additive :=
    Functor.additive_of_iso ((toHomotopyCategory.{u, v, w} A).commShiftIso k)
  exact Functor.additive_of_full_essSurj_comp (toHomotopyCategory.{u, v, w} A) _

end DifferentialGradedModule
