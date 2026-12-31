/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PowerFamilyBridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.InverseSection.Reindex
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic

/-!
# Comparison of two constructions of the powers of an invertible module

Let `L` be an invertible sheaf of modules. Its power of degree `n : ℤ` ([Stacks, Tag 01CU]) is
constructed in two ways: `DCAG.SheafOfModules.TensorPower.tensorPower` is the image of the structure
sheaf under the `n`-th power of the autoequivalence `- ⊗ L`, and
`AlgebraicGeometry.SheafOfModules.tensorPow` is the iterated tensor product of `L`, or of a chosen
inverse for negative `n`.

## Main definitions

* `DCAG.PowerFamilyBridge.tensorPowerIsoTensorPow`: the two constructions are isomorphic in every
  degree.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Limits DCAG.SheafOfModules.TensorSheafification

universe v u w

namespace DCAG.PowerFamilyBridge

attribute [local implicit_reducible] structureSheaf
  DCAG.SheafOfModules.TensorSheafification.sheafify
  DCAG.SheafOfModules.Tensor.sheafTensor

attribute [local irreducible] PresheafOfModules.sheafification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.braidedCategory

variable (L : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))

/-! ### The comparison -/

open AlgebraicGeometry.SheafOfModules DCAG.SheafOfModules.TensorPower
open DCAG.InverseSection (tensorPowReindexIso)

variable [DCAG.SheafOfModules.IsInvertible 𝒪 h𝒪 L]

/-- The two constructions of the powers of an invertible module are isomorphic in every nonnegative
degree. -/
def natIso : (k : ℕ) → tensorPower 𝒪 h𝒪 L (k : ℤ) ≅ tensorPow 𝒪 h𝒪 L (k : ℤ)
  | 0 =>
      tensorPowerReindex 𝒪 h𝒪 L (show ((0 : ℕ) : ℤ) = 0 by norm_num) ≪≫
        eqToIso (tensorPower_zero 𝒪 h𝒪 L) ≪≫ (tensorPowZeroIso 𝒪 h𝒪 L).symm ≪≫
        tensorPowReindexIso 𝒪 h𝒪 L (show (0 : ℤ) = ((0 : ℕ) : ℤ) by norm_num)
  | (k + 1) =>
      tensorPowerReindex 𝒪 h𝒪 L (show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring) ≪≫
        (tensorPowerSuccIso 𝒪 h𝒪 L (k : ℤ)).symm ≪≫
        (tensorIso 𝒪 h𝒪 (tensorPower 𝒪 h𝒪 L (k : ℤ)) L).symm ≪≫
        whiskerRightIso (natIso k) L ≪≫
        (tensorPowSuccIso 𝒪 h𝒪 L (k : ℤ)).symm ≪≫
        tensorPowReindexIso 𝒪 h𝒪 L
          (show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring)

/-- The two constructions of the powers of an invertible module are isomorphic in every nonpositive
degree. -/
def negIso : (k : ℕ) → tensorPower 𝒪 h𝒪 L (-(k : ℤ)) ≅ tensorPow 𝒪 h𝒪 L (-(k : ℤ))
  | 0 =>
      tensorPowerReindex 𝒪 h𝒪 L (show -((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by norm_num) ≪≫
        natIso 𝒪 h𝒪 L 0 ≪≫
        tensorPowReindexIso 𝒪 h𝒪 L (show ((0 : ℕ) : ℤ) = -((0 : ℕ) : ℤ) by norm_num)
  | (k + 1) =>
      tensorPowerReindex 𝒪 h𝒪 L
          (show -((k + 1 : ℕ) : ℤ) = -((k : ℤ) + 1) by push_cast; ring) ≪≫
        Functor.preimageIso
          ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
            ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp J 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).flip.obj L)
          (tensorPowerSuccIso 𝒪 h𝒪 L (-((k : ℤ) + 1)) ≪≫
            tensorPowerReindex 𝒪 h𝒪 L (show -((k : ℤ) + 1) + 1 = -(k : ℤ) by ring) ≪≫
            negIso k ≪≫
            tensorPowReindexIso 𝒪 h𝒪 L (show -(k : ℤ) = -((k : ℤ) + 1) + 1 by ring) ≪≫
            tensorPowSuccIso 𝒪 h𝒪 L (-((k : ℤ) + 1)) ≪≫
            tensorIso 𝒪 h𝒪 (tensorPow 𝒪 h𝒪 L (-((k : ℤ) + 1))) L) ≪≫
        tensorPowReindexIso 𝒪 h𝒪 L
          (show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring)

/-- The two constructions of the powers of an invertible module are isomorphic in every integer
degree. -/
def tensorPowerIsoTensorPow (n : ℤ) : tensorPower 𝒪 h𝒪 L n ≅ tensorPow 𝒪 h𝒪 L n :=
  match n with
  | Int.ofNat k =>
      tensorPowerReindex 𝒪 h𝒪 L (show (Int.ofNat k) = ((k : ℕ) : ℤ) by rfl) ≪≫
        natIso 𝒪 h𝒪 L k ≪≫
        tensorPowReindexIso 𝒪 h𝒪 L (show ((k : ℕ) : ℤ) = (Int.ofNat k) by rfl)
  | Int.negSucc k =>
      tensorPowerReindex 𝒪 h𝒪 L
          (show (Int.negSucc k) = -((k + 1 : ℕ) : ℤ) by
            rw [Int.negSucc_eq]; push_cast; ring) ≪≫
        negIso 𝒪 h𝒪 L (k + 1) ≪≫
        tensorPowReindexIso 𝒪 h𝒪 L
          (show -((k + 1 : ℕ) : ℤ) = (Int.negSucc k) by
            rw [Int.negSucc_eq]; push_cast; ring)

end DCAG.PowerFamilyBridge
