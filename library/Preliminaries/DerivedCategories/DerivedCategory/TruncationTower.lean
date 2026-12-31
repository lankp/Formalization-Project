/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/TruncationTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Preliminaries.DerivedCategories.DerivedCategory.Basic

/-!
# The tower of canonical truncations from below

## Main definitions

* `DCAG.DerivedLimit.truncGETower`: for an object `E` of the derived category of an abelian
  category, the inverse system `n ↦ τ_{≥ -n} E`.

## References

* [Stacks Project, Tag 0D62](https://stacks.math.columbia.edu/tag/0D62)
* [Stacks Project, Tag 0H72](https://stacks.math.columbia.edu/tag/0H72)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace DCAG.DerivedLimit

variable (A : Type u) [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The inverse system `n ↦ τ_{≥ -n} E` of canonical truncations from below of an object `E` of
a derived category, with the canonical comparison maps `τ_{≥ -(n+1)} E ⟶ τ_{≥ -n} E` as its
transition maps. -/
def truncGETower (E : DerivedCategory A) : ℕᵒᵖ ⥤ DerivedCategory A :=
  Functor.ofOpSequence
    (X := fun n : ℕ ↦ (DerivedCategory.TStructure.t.truncGE (-(n : ℤ))).obj E) fun n ↦
    (DerivedCategory.TStructure.t.natTransTruncGEOfLE
      (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by lia)).app E

/-- The `n`-th term of the truncation tower is the truncation `τ_{≥ -n} E`. -/
@[simp]
theorem truncGETower_obj (E : DerivedCategory A) (n : ℕ) :
    (truncGETower A E).obj ⟨n⟩ = (DerivedCategory.TStructure.t.truncGE (-(n : ℤ))).obj E :=
  rfl

/-- The transition map of the truncation tower is the canonical comparison map between two
truncations from below. -/
@[simp]
theorem truncGETower_map_homOfLE_succ (E : DerivedCategory A) (n : ℕ) :
    (truncGETower A E).map (homOfLE (Nat.le_succ n)).op =
      (DerivedCategory.TStructure.t.natTransTruncGEOfLE
        (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by lia)).app E :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

end DCAG.DerivedLimit
