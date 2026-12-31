/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Limits/Shapes/FiniteProducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Data.Set.Finite.Basic

/-!
# Coproducts of families with finitely many nonzero members

## Main results

* `CategoryTheory.Limits.hasCoproduct_of_finite_not_isZero`: such a family has a coproduct in a
  category with finite coproducts.

## References

* [Stacks Project, Tag 012Z](https://stacks.math.columbia.edu/tag/012Z)
-/

@[expose] public section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C]

/-- In a category with finite coproducts, a family with finitely many nonzero members has a
coproduct. -/
theorem hasCoproduct_of_finite_not_isZero {J : Type*} [HasFiniteCoproducts C] (f : J → C)
    (hf : {j | ¬ IsZero (f j)}.Finite) : HasCoproduct f :=
  HasColimit.mk
    { cocone := Cofan.mk (∐ fun j : hf.toFinset ↦ f j) fun j ↦
        open scoped Classical in
        if h : IsZero (f j) then h.to_ _
        else Sigma.ι (fun j : hf.toFinset ↦ f j) ⟨j, hf.mem_toFinset.2 h⟩
      isColimit := Cofan.IsColimit.mk _ (fun t ↦ Sigma.desc fun j : hf.toFinset ↦ t.inj j)
        (fun t j ↦ by
          by_cases h : IsZero (f j)
          · exact h.eq_of_src _ _
          · simp [h])
        (fun t m hm ↦ Sigma.hom_ext (f := fun j : hf.toFinset ↦ f j) _ _ fun j ↦ by
          have hj : ¬ IsZero (f j) := hf.mem_toFinset.1 j.2
          simpa [hj] using hm j) }

end CategoryTheory.Limits
