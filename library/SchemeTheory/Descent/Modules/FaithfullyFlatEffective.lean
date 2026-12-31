/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Modules/FaithfullyFlatEffective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.UniversallyInjective.Defs

/-!
# Faithfully flat ring maps are universally injective

## Main results

* `Algebra.UniversallyInjective.of_faithfullyFlat`: the statement above.

## References

* [Stacks Project, Tag 08WP](https://stacks.math.columbia.edu/tag/08WP)
-/

@[expose] public section

open scoped TensorProduct

universe u w

/-- A faithfully flat ring map is universally injective. -/
theorem Algebra.UniversallyInjective.of_faithfullyFlat (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Module.FaithfullyFlat R A] : Algebra.UniversallyInjective R A := by
  intro Q _ _
  have h : Function.Injective (TensorProduct.mk R A Q 1) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective Q
  have hfac : ⇑((TensorProduct.mk R A Q) 1) =
      ((Algebra.linearMap R A).rTensor Q) ∘ ((_root_.TensorProduct.lid R Q).symm) := by
    funext q
    simp
  rw [hfac] at h
  intro x y hxy
  obtain ⟨x', rfl⟩ := (_root_.TensorProduct.lid R Q).symm.surjective x
  obtain ⟨y', rfl⟩ := (_root_.TensorProduct.lid R Q).symm.surjective y
  exact congrArg _ (h hxy)
