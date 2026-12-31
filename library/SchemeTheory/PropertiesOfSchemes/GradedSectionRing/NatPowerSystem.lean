/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedSectionRing/NatPowerSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.TensorPowerAssoc.Basic
public import SchemeTheory.ConstructionsOfSchemes.GradedSectionRing.PowerSystemComparison

/-!
# The tensor powers of an object as a power system

## Main definitions

* `DCAG.GradedSections.natPowerSystem`: the powers `tensorPow L n` of an object `L` of a monoidal
  category as a `DCAG.Monoidal.PowerSystem`
* `DCAG.SheafOfModules.Invertible.natTensorPowCompare`: for an invertible module `L`, their
  comparison with the integer tensor powers

## Main results

* `DCAG.Monoidal.PowerSystem.compare_sectionMul`: the comparison of two power systems is
  multiplicative on global sections.
* `DCAG.GradedSections.mul_eq_sectionMul`: the product of sections of powers of `L` is that of the
  power system.
* `DCAG.SheafOfModules.Invertible.mul_comp_natTensorPowCompare`: the comparison with the integer
  powers is multiplicative.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.MonoidalCategory (tensorPow)
open DCAG.SheafOfModules (IsInvertible)

universe v u w

namespace DCAG.Monoidal.PowerSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product `s ⊗ t` of global sections is `t` followed by `s ▷ N`. -/
theorem sectionTensor_eq_comp_whiskerRight {M N : C} (s : 𝟙_ C ⟶ M) (t : 𝟙_ C ⟶ N) :
    sectionTensor s t = t ≫ (λ_ N).inv ≫ (s ▷ N) := by
  rw [sectionTensor, tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality,
    Category.assoc]

/-- The comparison of two power systems preserves the unit section. -/
theorem compare_sectionOne (S T : PowerSystem C) (β : S.gen ≅ T.gen) :
    S.sectionOne ≫ (compare S T β 0).hom = T.sectionOne := by
  simp [sectionOne, compare_zero]

/-- The comparison of two power systems is multiplicative on global sections. -/
theorem compare_sectionMul (S T : PowerSystem C) (β : S.gen ≅ T.gen) {a b : ℕ}
    (s : 𝟙_ C ⟶ S.obj a) (t : 𝟙_ C ⟶ S.obj b) :
    T.sectionMul (s ≫ (compare S T β a).hom) (t ≫ (compare S T β b).hom)
      = S.sectionMul s t ≫ (compare S T β (a + b)).hom := by
  rw [sectionMul, sectionMul, ← sectionTensor_comp_tensorHom, Category.assoc, compare_mul,
    Category.assoc]

end DCAG.Monoidal.PowerSystem

namespace DCAG.GradedSections

open DCAG.TensorPowers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local implicit_reducible] tensorPow

/-- The tensor powers `tensorPow L n` as a power system; its structure isomorphisms are
identities. -/
@[implicit_reducible]
def natPowerSystem (L : C) : DCAG.Monoidal.PowerSystem C where
  gen := L
  obj := tensorPow L
  objZeroIso := Iso.refl _
  succIso _ := Iso.refl _

/-- The generator of `natPowerSystem L` is `L`. -/
@[simp]
theorem natPowerSystem_gen (L : C) : (natPowerSystem L).gen = L := rfl

/-- The `n`-th object of `natPowerSystem L` is `tensorPow L n`. -/
@[simp]
theorem natPowerSystem_obj (L : C) (n : ℕ) : (natPowerSystem L).obj n = tensorPow L n := rfl

/-- The isomorphism of the zeroth power with the unit in `natPowerSystem L` is the identity. -/
@[simp]
theorem natPowerSystem_objZeroIso (L : C) : (natPowerSystem L).objZeroIso = Iso.refl _ := rfl

/-- The isomorphisms `tensorPow L n ⊗ L ≅ tensorPow L (n + 1)` in `natPowerSystem L` are
identities. -/
@[simp]
theorem natPowerSystem_succIso (L : C) (n : ℕ) : (natPowerSystem L).succIso n = Iso.refl _ := rfl

/-- The multiplication isomorphisms of `natPowerSystem L` are `powAddIso`. -/
theorem natPowerSystem_mulIso (L : C) (n : ℕ) : ∀ m : ℕ,
    (natPowerSystem L).mulIso n m = powAddIso L n m
  | 0 => by
      refine Iso.ext ?_
      change (tensorPow L n ◁ 𝟙 (𝟙_ C)) ≫ (ρ_ (tensorPow L n)).hom
        = (powAddIso L n 0).hom
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, powAddIso_zero_right]
  | m + 1 => by
      refine Iso.ext ?_
      change (tensorPow L n ◁ 𝟙 (tensorPow L m ⊗ L)) ≫
          (α_ (tensorPow L n) (tensorPow L m) L).inv ≫
          (((natPowerSystem L).mulIso n m).hom ▷ L) ≫ 𝟙 ((natPowerSystem L).obj (n + m) ⊗ L)
        = (powAddIso L n (m + 1)).hom
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id,
        natPowerSystem_mulIso L n m, powAddIso_hom, powAddIso_hom, powAdd_succ]

/-- Multiplication with a section `s` in the first factor of `A ⊗ (B ⊗ D)` is that in `A ⊗ B`,
tensored with `D`. -/
theorem coherence_leftUnitor_inv_whiskerRight {A B D E : C} (s : 𝟙_ C ⟶ A) (f : A ⊗ B ⟶ E) :
    (λ_ (B ⊗ D)).inv ≫ (s ▷ (B ⊗ D)) ≫ (α_ A B D).inv ≫ (f ▷ D)
      = ((λ_ B).inv ≫ (s ▷ B) ≫ f) ▷ D := by
  have hcoh : (λ_ (B ⊗ D)).inv ≫ (α_ (𝟙_ C) B D).inv = (λ_ B).inv ▷ D := by
    monoidal_coherence
  rw [associator_inv_naturality_left_assoc, ← Category.assoc, hcoh]
  simp only [comp_whiskerRight]

/-- Multiplication with a section `s` is `s` in the first factor, followed by `powAdd`. -/
theorem mulMap_eq_powAdd {L : C} {n : ℕ} (s : powSections L n) : ∀ m : ℕ,
    mulMap s m = (λ_ (tensorPow L m)).inv ≫ (s ▷ tensorPow L m) ≫ powAdd L n m
  | 0 => by
      change s = (λ_ (𝟙_ C)).inv ≫ (s ▷ (𝟙_ C)) ≫ (ρ_ (tensorPow L n)).hom
      rw [rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  | m + 1 => by
      change mulMap s m ▷ L
        = (λ_ (tensorPow L m ⊗ L)).inv ≫ (s ▷ (tensorPow L m ⊗ L)) ≫
            (α_ (tensorPow L n) (tensorPow L m) L).inv ≫ (powAdd L n m ▷ L)
      rw [coherence_leftUnitor_inv_whiskerRight, mulMap_eq_powAdd s m]

/-- The product of sections of tensor powers of `L` is that of the power system
`natPowerSystem L`. -/
theorem mul_eq_sectionMul {L : C} {n m : ℕ} (s : powSections L n) (t : powSections L m) :
    mul s t = (natPowerSystem L).sectionMul s t := by
  rw [DCAG.Monoidal.PowerSystem.sectionMul, natPowerSystem_mulIso, powAddIso_hom, mul_def,
    mulMap_eq_powAdd, DCAG.Monoidal.PowerSystem.sectionTensor_eq_comp_whiskerRight]
  simp only [natPowerSystem_obj, Category.assoc]

/-- The unit section of `natPowerSystem L` is the identity of the unit object. -/
@[simp]
theorem natPowerSystem_sectionOne (L : C) :
    (natPowerSystem L).sectionOne = 𝟙 (𝟙_ C) := rfl

end DCAG.GradedSections

namespace DCAG.SheafOfModules.Invertible

open DCAG.TensorPowers DCAG.GradedSections

attribute [local instance] DCAG.SheafOfModules.monoidalCategory
  DCAG.SheafOfModules.braidedCategory DCAG.SheafOfModules.symmetricCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  (L : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [IsInvertible O hO L]

/-- For an invertible module `L`, the isomorphism of `tensorPow L n` with the integer tensor
power. -/
def natTensorPowCompare (n : ℕ) :
    tensorPow L n ≅ DCAG.SheafOfModules.TensorPower.tensorPower O hO L (n : ℤ) :=
  DCAG.Monoidal.PowerSystem.compare (natPowerSystem L) (tensorPowerSystem O hO L)
    (Iso.refl L) n

/-- The isomorphism `natTensorPowCompare` preserves the unit section. -/
theorem natTensorPowCompare_sectionOne :
    (natPowerSystem L).sectionOne ≫ (natTensorPowCompare O hO L 0).hom
      = (tensorPowerSystem O hO L).sectionOne :=
  DCAG.Monoidal.PowerSystem.compare_sectionOne (natPowerSystem L) (tensorPowerSystem O hO L)
    (Iso.refl L)

/-- The isomorphisms `natTensorPowCompare` are multiplicative on global sections. -/
theorem mul_comp_natTensorPowCompare {a b : ℕ} (s : powSections L a) (t : powSections L b) :
    mul s t ≫ (natTensorPowCompare O hO L (a + b)).hom
      = (tensorPowerSystem O hO L).sectionMul (s ≫ (natTensorPowCompare O hO L a).hom)
          (t ≫ (natTensorPowCompare O hO L b).hom) := by
  rw [mul_eq_sectionMul]
  exact (DCAG.Monoidal.PowerSystem.compare_sectionMul (natPowerSystem L)
    (tensorPowerSystem O hO L) (Iso.refl L) s t).symm

end DCAG.SheafOfModules.Invertible
