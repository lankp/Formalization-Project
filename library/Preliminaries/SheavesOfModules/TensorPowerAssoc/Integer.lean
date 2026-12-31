/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorPowerAssoc/Integer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.TensorPowerAssoc.Basic
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# The integer addition law is the nonnegative one, in nonnegative degree

## Main results

* `DCAG.TensorPowers.TensorInverse.addNatIso_natCast`: in nonnegative degree the integer addition
  law is the nonnegative one.
* `DCAG.TensorPowers.TensorInverse.addIso_natCast`: the comparison, for
  `DCAG.TensorPowers.TensorInverse.addIso` itself.
* `DCAG.TensorPowers.TensorInverse.addIso_zero_right_natCast`: the right unit constraint for the
  integer addition law, in nonnegative degree.
* `DCAG.TensorPowers.TensorInverse.addIso_zero_left_natCast`: the left unit constraint for the
  integer addition law, in nonnegative degree.
* `DCAG.TensorPowers.TensorInverse.addIso_one_right_natCast`: the degree-one normalisation for the
  integer addition law.
* `DCAG.TensorPowers.TensorInverse.addIso_assoc_natCast`: the associativity constraint for the
  integer addition law, in nonnegative degree.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory DCAG.GradedSections
open CategoryTheory.MonoidalCategory (tensorPow)

namespace DCAG.TensorPowers.TensorInverse

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

attribute [local implicit_reducible] tensorPow
  DCAG.TensorPowers.intTensorPow

/-- In nonnegative degree the integer addition law is the nonnegative one. -/
theorem addNatIso_natCast {L : C} (h : TensorInverse L) (a : ℕ) : ∀ k : ℕ,
    h.addNatIso (a : ℤ) k = powAddIso L a k
  | 0 => by
      rw [show h.addNatIso (a : ℤ) 0 = ρ_ (tensorPow L a) ≪≫ Iso.refl _ from rfl,
        Iso.trans_refl]
      exact (powAddIso_zero_right L a).symm
  | k + 1 => by
      refine Iso.ext ?_
      change (tensorPow L a ◁ 𝟙 (tensorPow L (k + 1))) ≫
          (α_ (tensorPow L a) (tensorPow L k) L).inv ≫
            ((h.addNatIso (a : ℤ) k).hom ▷ L) ≫
              𝟙 (intTensorPow L h.inv ((a : ℤ) + (k : ℤ)) ⊗ L) ≫
                𝟙 (intTensorPow L h.inv ((a : ℤ) + (k : ℤ)) ⊗ L) =
        (α_ (tensorPow L a) (tensorPow L k) L).inv ≫ ((powAddIso L a k).hom ▷ L)
      rw [whiskerLeft_id, Category.id_comp, Category.comp_id, Category.comp_id,
        addNatIso_natCast h a k]

/-- The comparison, for `DCAG.TensorPowers.TensorInverse.addIso` itself. -/
theorem addIso_natCast {L : C} (h : TensorInverse L) (a k : ℕ) :
    h.addIso (a : ℤ) (k : ℤ) = powAddIso L a k := addNatIso_natCast h a k

/-- The right unit constraint for the integer addition law, in nonnegative degree. -/
theorem addIso_zero_right_natCast {L : C} (h : TensorInverse L) (a : ℕ) :
    h.addIso (a : ℤ) ((0 : ℕ) : ℤ) = ρ_ (tensorPow L a) := by
  rw [addIso_natCast, powAddIso_zero_right]

/-- The left unit constraint for the integer addition law, in nonnegative degree. -/
theorem addIso_zero_left_natCast {L : C} (h : TensorInverse L) (k : ℕ) :
    h.addIso ((0 : ℕ) : ℤ) (k : ℤ) ≪≫ powCongrIso L (Nat.zero_add k) =
      λ_ (tensorPow L k) := by
  rw [addIso_natCast, powAddIso_zero_left]

/-- The degree-one normalisation for the integer addition law. -/
theorem addIso_one_right_natCast {L : C} (h : TensorInverse L) (a : ℕ) :
    h.addIso (a : ℤ) ((1 : ℕ) : ℤ) = whiskerLeftIso (tensorPow L a) (λ_ L) := by
  rw [addIso_natCast, powAddIso_one_right]

/-- The associativity constraint for the integer addition law, in nonnegative degree. -/
@[sga "5 VI 1.3.4" "partial"]
theorem addIso_assoc_natCast {L : C} (h : TensorInverse L) (a b c : ℕ) :
    whiskerRightIso (h.addIso (a : ℤ) (b : ℤ)) (tensorPow L c) ≪≫
        h.addIso ((a + b : ℕ) : ℤ) (c : ℤ) =
      α_ (tensorPow L a) (tensorPow L b) (tensorPow L c) ≪≫
        whiskerLeftIso (tensorPow L a) (h.addIso (b : ℤ) (c : ℤ)) ≪≫
          h.addIso (a : ℤ) ((b + c : ℕ) : ℤ) ≪≫ powCongrIso L (Nat.add_assoc a b c).symm := by
  rw [addIso_natCast, addIso_natCast, addIso_natCast, addIso_natCast]
  exact powAddIso_assoc L a b c

end DCAG.TensorPowers.TensorInverse

end
