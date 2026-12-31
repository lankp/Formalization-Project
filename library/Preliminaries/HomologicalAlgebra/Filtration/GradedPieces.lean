/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Filtration/GradedPieces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Filtration.Preadditive
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Graded pieces of a filtered object

## Main definitions

* `CategoryTheory.FilteredObject.grMap`: the functor `A ↦ F^jA/F^iA` for `f : i ⟶ j`.
* `CategoryTheory.FilteredObject.gr`: the functor `A ↦ gr^p(A) = F^pA/F^{p+1}A` for decreasing
  filtrations indexed by `ℤ`.

## Main results

* `CategoryTheory.FilteredObject.grMap_additive`: these functors are additive.

## References

* [Stacks Project, Tag 0120](https://stacks.math.columbia.edu/tag/0120)
-/

@[expose] public section

namespace CategoryTheory

open Limits Opposite

variable {C : Type*} [Category* C] {I : Type*} [Category* I]

namespace FilteredObject

open Filtration

section GrMap

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The functor that maps a filtered object `A` to the graded piece `F^jA/F^iA`, for `f : i ⟶ j`. -/
@[implicit_reducible, simps -isSimp]
noncomputable def grMap {i j : I} (f : i ⟶ j) : FilteredObject C I ⥤ C where
  obj A := cokernel (A.filtration.step f)
  map {A B} φ := cokernel.map (A.filtration.step f) (B.filtration.step f)
    (φ.natTrans.app i) (φ.natTrans.app j) (step_natTrans_app φ f)
  map_id A := by ext; simp
  map_comp φ ψ := by ext; simp

variable {i j : I} (f : i ⟶ j)

/-- The projection from `F^jA` to the graded piece `F^jA/F^iA`. -/
noncomputable def grMapπ (A : FilteredObject C I) : A.filtration.obj j ⟶ (grMap f).obj A :=
  cokernel.π (A.filtration.step f)

/-- The projection to the graded piece is an epimorphism. -/
instance (A : FilteredObject C I) : Epi (grMapπ f A) := inferInstanceAs (Epi (cokernel.π _))

/-- The projections to the graded pieces are natural. -/
@[reassoc (attr := simp)]
lemma grMapπ_map {A B : FilteredObject C I} (φ : A ⟶ B) :
    grMapπ f A ≫ (grMap f).map φ = φ.natTrans.app j ≫ grMapπ f B :=
  cokernel.π_desc _ _ _

/-- Two morphisms from a graded piece are equal if their compositions with the projection are. -/
lemma grMap_hom_ext {A : FilteredObject C I} {W : C} {u v : (grMap f).obj A ⟶ W}
    (h : grMapπ f A ≫ u = grMapπ f A ≫ v) : u = v :=
  coequalizer.hom_ext h

/-- The functor `grMap f` preserves zero morphisms. -/
instance grMap_preservesZeroMorphisms : (grMap (C := C) f).PreservesZeroMorphisms where
  map_zero := by intros; apply grMap_hom_ext; simp

end GrMap

section Gr

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The morphism `op (p + 1) ⟶ op p` of `ℤᵒᵖ`. Reducible, so that `gr p` unfolds to `grMap`. -/
abbrev succHom (p : ℤ) : op (p + 1) ⟶ op p := opHomOfLE (Int.lt_succ p).le

/-- The functor that maps an object with a decreasing filtration indexed by `ℤ` to
`gr^p(A) = F^pA/F^{p+1}A`. Reducible, so that the lemmas on `grMap` apply. -/
@[stacks 0120 "the graded pieces `gr^p(A) = F^pA/F^{p+1}A` of the text before 05SP, as functors",
  ega "0 11.1.1" "partial", ega "0 13.6.4"]
noncomputable abbrev gr (p : ℤ) : FilteredObject C ℤᵒᵖ ⥤ C := grMap (succHom p)

end Gr

section Additive

variable [Preadditive C] [HasCokernels C] {i j : I} (f : i ⟶ j)

/-- The functor `grMap f` is additive. -/
instance grMap_additive : (grMap (C := C) f).Additive where
  map_add := by intros; apply grMap_hom_ext; simp

end Additive

end FilteredObject

end CategoryTheory
