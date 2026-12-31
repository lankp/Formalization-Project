/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/BaseChange/Coreflection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Morphisms into the image of a localization

Let `F` be an endofunctor with a natural transformation `η : 𝟭 ⟶ F` that is an isomorphism on the
objects `F X`.  Every morphism `T ⟶ F X` is zero if `F T = 0`.

## References

* [Stacks Project, Tag 0A6R](https://stacks.math.columbia.edu/tag/0A6R)
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.LocalCohomology

/-- Let `η : 𝟭 ⟶ F` be an isomorphism on every object `F X`.  If `F T = 0`, then every morphism
`T ⟶ F X` is zero. -/
lemma hom_eq_zero_of_localization {C : Type*} [Category C] [HasZeroMorphisms C]
    (F : C ⥤ C) (η : 𝟭 C ⟶ F) (hη : ∀ X, IsIso (η.app (F.obj X)))
    {T X : C} (hT : IsZero (F.obj T)) (g : T ⟶ F.obj X) : g = 0 := by
  have := hη X
  apply (cancel_mono (η.app (F.obj X))).1
  rw [zero_comp, ← Functor.id_map (f := g), η.naturality, hT.eq_of_tgt (η.app T) 0, zero_comp]

end DCAG.LocalCohomology
