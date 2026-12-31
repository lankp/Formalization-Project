/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/SerreClass/WeakSerreClassInf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak

/-!
# The intersection of two weak Serre classes

The intersection of two weak Serre subcategories of an abelian category is a weak Serre subcategory.

## Main results

* `CategoryTheory.ObjectProperty.isWeakSerreClass_inf`: `P ⊓ Q` is a weak Serre class if `P` and `Q`
  are

## References

* [Stacks Project, Tag 02MO](https://stacks.math.columbia.edu/tag/02MO)
* [Stacks Project, Tag 0754](https://stacks.math.columbia.edu/tag/0754)
-/

@[expose] public section

universe v u

namespace CategoryTheory.ObjectProperty

open Limits ZeroObject

variable {C : Type u} [Category.{v} C] [Abelian C] (P Q : ObjectProperty C)

/-- The intersection of two weak Serre classes is a weak Serre class. -/
instance isWeakSerreClass_inf [P.IsWeakSerreClass] [Q.IsWeakSerreClass] :
    (P ⊓ Q).IsWeakSerreClass :=
  (isWeakSerreClass_iff_prop_obj₂_of_exact _).2
    ⟨⟨0, P.prop_of_isZero (isZero_zero C), Q.prop_of_isZero (isZero_zero C)⟩,
      fun S hS h₀ h₁ h₃ h₄ ↦ ⟨P.prop_obj₂_of_exact S hS h₀.1 h₁.1 h₃.1 h₄.1,
        Q.prop_obj₂_of_exact S hS h₀.2 h₁.2 h₃.2 h₄.2⟩⟩

end CategoryTheory.ObjectProperty
