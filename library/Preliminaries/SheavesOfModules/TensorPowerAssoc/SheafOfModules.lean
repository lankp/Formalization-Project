/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorPowerAssoc/SheafOfModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.TensorPowerAssoc.Integer
public import Preliminaries.SheavesOfModules.TensorPowers.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionRingGeometric.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandSheafify
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# The coherence of the multiplication on the tensor powers of an invertible sheaf of modules

## Main definitions

* `AlgebraicGeometry.SheafOfModules.tensorPowNatCongrIso`: the transport of a tensor power along an
  equality of nonnegative degrees.

## Main results

* `AlgebraicGeometry.SheafOfModules.tensorPowAddIso_natCast`: in nonnegative degree the addition law
  on tensor powers is `DCAG.GradedSections.powAddIso`, whose coherence is proved in
  `library/Preliminaries/SheavesOfModules/TensorPowerAssoc/Basic.lean`.
* `AlgebraicGeometry.SheafOfModules.tensorPowAddIso_zero_right_natCast`: the right unit constraint:
  multiplication by `L ^⊗ 0` on the right is the right unitor.
* `AlgebraicGeometry.SheafOfModules.tensorPowAddIso_zero_left_natCast`: the left unit constraint:
  multiplication by `L ^⊗ 0` on the left is the left unitor.
* `AlgebraicGeometry.SheafOfModules.tensorPowAddIso_one_right_natCast`: the normalisation in degree
  one.
* `AlgebraicGeometry.SheafOfModules.tensorPowAddIso_assoc_natCast`: the multiplication of the
  non-negative tensor powers is associative.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

universe v u w

open CategoryTheory MonoidalCategory BraidedCategory DCAG.SheafOfModules.TensorSheafification
  DCAG.TensorPowers
open DCAG.GradedSections
open DCAG.SheafOfModules (IsInvertible)

namespace AlgebraicGeometry.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (DCAG.ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.braidedCategory

variable (L : _root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) [IsInvertible 𝒪 h𝒪 L]

/-- The transport of a tensor power along an equality of nonnegative degrees. -/
noncomputable abbrev tensorPowNatCongrIso {a b : ℕ} (hab : a = b) :
    tensorPow 𝒪 h𝒪 L (a : ℤ) ≅ tensorPow 𝒪 h𝒪 L (b : ℤ) :=
  powCongrIso L hab

/-- In nonnegative degree the addition law on tensor powers is `DCAG.GradedSections.powAddIso`,
whose coherence is proved in `library/Preliminaries/SheavesOfModules/TensorPowerAssoc/Basic.lean`.
-/
theorem tensorPowAddIso_natCast (a b : ℕ) :
    tensorPowAddIso 𝒪 h𝒪 L (a : ℤ) (b : ℤ) = powAddIso L a b :=
  TensorInverse.addIso_natCast _ a b

/-- The right unit constraint: multiplication by `L ^⊗ 0` on the right is the right unitor. -/
@[stacks 01CU "canonical multiplication and coherence"]
theorem tensorPowAddIso_zero_right_natCast (a : ℕ) :
    tensorPowAddIso 𝒪 h𝒪 L (a : ℤ) ((0 : ℕ) : ℤ) = ρ_ (tensorPow 𝒪 h𝒪 L (a : ℤ)) :=
  TensorInverse.addIso_zero_right_natCast _ a

/-- The left unit constraint: multiplication by `L ^⊗ 0` on the left is the left unitor. -/
@[stacks 01CU "canonical multiplication and coherence"]
theorem tensorPowAddIso_zero_left_natCast (b : ℕ) :
    tensorPowAddIso 𝒪 h𝒪 L ((0 : ℕ) : ℤ) (b : ℤ) ≪≫
        tensorPowNatCongrIso 𝒪 h𝒪 L (Nat.zero_add b) =
      λ_ (tensorPow 𝒪 h𝒪 L (b : ℤ)) :=
  TensorInverse.addIso_zero_left_natCast _ b

/-- The normalisation in degree one. -/
@[stacks 01CU "canonical multiplication and coherence"]
theorem tensorPowAddIso_one_right_natCast (a : ℕ) :
    tensorPowAddIso 𝒪 h𝒪 L (a : ℤ) ((1 : ℕ) : ℤ) =
      whiskerLeftIso (tensorPow 𝒪 h𝒪 L (a : ℤ)) (tensorPowOneIso 𝒪 h𝒪 L) :=
  TensorInverse.addIso_one_right_natCast _ a

/-- The multiplication of the non-negative tensor powers is associative. -/
@[stacks 01CU "canonical multiplication and coherence"]
theorem tensorPowAddIso_assoc_natCast (a b c : ℕ) :
    whiskerRightIso (tensorPowAddIso 𝒪 h𝒪 L (a : ℤ) (b : ℤ)) (tensorPow 𝒪 h𝒪 L (c : ℤ)) ≪≫
        tensorPowAddIso 𝒪 h𝒪 L ((a + b : ℕ) : ℤ) (c : ℤ) =
      α_ (tensorPow 𝒪 h𝒪 L (a : ℤ)) (tensorPow 𝒪 h𝒪 L (b : ℤ)) (tensorPow 𝒪 h𝒪 L (c : ℤ)) ≪≫
        whiskerLeftIso (tensorPow 𝒪 h𝒪 L (a : ℤ)) (tensorPowAddIso 𝒪 h𝒪 L (b : ℤ) (c : ℤ)) ≪≫
          tensorPowAddIso 𝒪 h𝒪 L (a : ℤ) ((b + c : ℕ) : ℤ) ≪≫
            tensorPowNatCongrIso 𝒪 h𝒪 L (Nat.add_assoc a b c).symm :=
  TensorInverse.addIso_assoc_natCast _ a b c

end AlgebraicGeometry.SheafOfModules

end
