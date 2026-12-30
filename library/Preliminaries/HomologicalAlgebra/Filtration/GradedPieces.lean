/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Filtration/GradedPieces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.CategoryTheory.Pi.Basic
public import Preliminaries.HomologicalAlgebra.Filtration.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Preliminaries.HomologicalAlgebra.Subobject.Lattice
public import Preliminaries.HomologicalAlgebra.Filtration.Preadditive
import Preliminaries.Tags.StacksAttribute

/-!
# Graded pieces of a filtered object

For a filtered object `(A, F)` of an abelian category, the graded pieces are
`gr^p(A) = F^pA/F^{p+1}A`; they form an additive functor `gr^p : Fil(𝒜) ⥤ 𝒜`, and
`gr : Fil(𝒜) ⥤ Gr(𝒜)` is the graded object with `p`-th piece `gr^p(A)`. For an index arrow
`f : i ⟶ j`, the rows `0 → F^iA → F^jA → gr_f(A) → 0` are short exact. The quotients
`X ↦ X/F^iX` form functors, and along `φ : i ⟶ j` the graded piece `gr_φ(X)` includes into
`X/F^iX` with the transition `X/F^iX ⟶ X/F^jX` vanishing on it.

## Main definitions

* `FilteredObject.grMap`: the graded piece `F^jA/F^iA` along an index arrow `f : i ⟶ j`, as a
  functor on filtered objects.
* `FilteredObject.gr`: the graded piece `gr^p(A) = F^pA/F^{p+1}A` of a decreasing
  `ℤ`-filtration.

## Main results

* `FilteredObject.grMap_additive`: `gr_f` is an additive functor.

## Implementation notes

The graded piece is defined along an arbitrary index arrow `f : i ⟶ j` as the cokernel of the
step `F^iA ⟶ F^jA`, which needs only zero morphisms and cokernels in `C`; `gr^p` is the case of
the arrow `op (p+1) ⟶ op p` of `ℤᵒᵖ`, and `grGraded` is `Functor.pi' gr`. The functors `grMap f`
and `quot i` are `def`s with a term-mode API (`grMapπ`, `grMap_hom_ext`, `grMapDesc`,
`grMapIsCokernel`, and `quotπ`, `quot_hom_ext`, `quotDesc`, `quotIsCokernel`); their projection
lemmas are not `simp` lemmas, and morphisms `(grMap f).obj X ⟶ W` are compared with
`grMap_hom_ext` rather than `ext`.
-/
@[expose] public section

namespace CategoryTheory

open Limits Opposite

variable {C : Type*} [Category* C] {I : Type*} [Category* I]

namespace FilteredObject

open Filtration

section GrMap

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The graded piece `F^jA/F^iA` along an index arrow `f : i ⟶ j`, as a functor on filtered
objects; Stacks' `gr^p` is the case `f : op (p+1) ⟶ op p` of `ℤᵒᵖ` (`FilteredObject.gr`). -/
@[implicit_reducible, simps -isSimp]
noncomputable def grMap {i j : I} (f : i ⟶ j) : FilteredObject C I ⥤ C where
  obj A := cokernel (A.filtration.step f)
  map {A B} φ := cokernel.map (A.filtration.step f) (B.filtration.step f)
    (φ.natTrans.app i) (φ.natTrans.app j) (step_natTrans_app φ f)
  map_id A := by ext; simp
  map_comp φ ψ := by ext; simp

variable {i j : I} (f : i ⟶ j)

/-- The projection `F^jA ⟶ gr_f(A)`. -/
noncomputable def grMapπ (A : FilteredObject C I) : A.filtration.obj j ⟶ (grMap f).obj A :=
  cokernel.π (A.filtration.step f)

/-- The projection `F^jA ⟶ gr_f(A)` is an epimorphism. -/
instance (A : FilteredObject C I) : Epi (grMapπ f A) := inferInstanceAs (Epi (cokernel.π _))

/-- Naturality of the projections `F^jA ⟶ gr_f(A)`. -/
@[reassoc (attr := simp)]
lemma grMapπ_map {A B : FilteredObject C I} (φ : A ⟶ B) :
    grMapπ f A ≫ (grMap f).map φ = φ.natTrans.app j ≫ grMapπ f B :=
  cokernel.π_desc _ _ _

/-- Morphisms out of a graded piece are determined by their composite with the projection. -/
lemma grMap_hom_ext {A : FilteredObject C I} {W : C} {u v : (grMap f).obj A ⟶ W}
    (h : grMapπ f A ≫ u = grMapπ f A ≫ v) : u = v :=
  coequalizer.hom_ext h

/-- `gr_f` preserves zero morphisms. -/
instance grMap_preservesZeroMorphisms : (grMap (C := C) f).PreservesZeroMorphisms where
  map_zero := by intros; apply grMap_hom_ext; simp

end GrMap

section Gr

variable [HasZeroMorphisms C] [HasCokernels C]

/-- The index arrow `op (p+1) ⟶ op p` of `ℤᵒᵖ`, i.e. `p ≤ p + 1`: the step `F^{p+1} ⊆ F^p` of a
decreasing `ℤ`-filtration. -/
abbrev succHom (p : ℤ) : op (p + 1) ⟶ op p := opHomOfLE (Int.lt_succ p).le

/-- Stacks' graded piece `gr^p(A) = F^pA/F^{p+1}A` of a decreasing `ℤ`-filtration (`I := ℤᵒᵖ`), as
a functor `Fil(𝒜) ⥤ 𝒜`; `(gr p).obj A = cokernel (A.filtration.step (succHom p))` by `rfl`. -/
@[stacks 0120 "the graded pieces `gr^p(A) = F^pA/F^{p+1}A` of the text before 05SP, as functors",
  ega "0 11.1.1" "partial",
  ega "0 13.6.4"]
noncomputable abbrev gr (p : ℤ) : FilteredObject C ℤᵒᵖ ⥤ C := grMap (succHom p)

end Gr

section Additive

variable [Preadditive C] [HasCokernels C] {i j : I} (f : i ⟶ j)

/-- `gr_f` is an additive functor. -/
instance grMap_additive : (grMap (C := C) f).Additive where
  map_add := by intros; apply grMap_hom_ext; simp

end Additive

end FilteredObject

end CategoryTheory
