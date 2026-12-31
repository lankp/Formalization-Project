/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/SemiRepresentable/PushPullNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# A characterization of the conjugate transformation

## Main results

* `DCAG.CategoryTheory.eq_conjugateEquiv`: a transformation of right adjoints that is compatible
  with the counits is the conjugate of the transformation of left adjoints.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u₁ u₂ v₁ v₂ u

namespace DCAG.CategoryTheory

open CategoryTheory

/-- Let `L₁ ⊣ R₁` and `L₂ ⊣ R₂`. A transformation `t : R₁ ⟶ R₂` that is compatible with `α : L₂ ⟶
L₁` and the counits is the conjugate of `α`. -/
theorem eq_conjugateEquiv {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
    {L₁ L₂ : A ⥤ B} {R₁ R₂ : B ⥤ A} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) (t : R₁ ⟶ R₂)
    (h : ∀ d, L₂.map (t.app d) ≫ adj₂.counit.app d = α.app (R₁.obj d) ≫ adj₁.counit.app d) :
    t = conjugateEquiv adj₁ adj₂ α := by
  ext d
  refine (adj₂.homEquiv (R₁.obj d) d).symm.injective ?_
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, h d,
    conjugateEquiv_counit adj₁ adj₂ α d]

end DCAG.CategoryTheory
