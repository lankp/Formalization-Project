/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Filtered/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Limits.Shapes.BinaryBiproducts
public import Preliminaries.HomologicalAlgebra.Subobject.Lattice
public import Preliminaries.HomologicalAlgebra.Subobject.Limits
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Filtration.Basic
public import Preliminaries.HomologicalAlgebra.Filtration.GradedPieces
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Filtrations of complexes

A filtered cochain complex of an abelian category `𝒜` is an object of
`FilteredObject (CochainComplex 𝒜 ℤ) ℤᵒᵖ`: a complex with a decreasing `ℤ`-indexed filtration by
subcomplexes. The filtered derived category of `𝒜` is the localization of the filtered complexes
whose filtration is finite in each degree at the morphisms that induce quasi-isomorphisms on the
graded pieces.

## Main definitions

* `CategoryTheory.Filtration.ofDiagram`: the filtration attached to a diagram of subobjects.
* `CategoryTheory.Filtration.IsDegreewiseFinite`: a filtration of a homological complex is finite in
  each degree.

## References

* [Stacks Project, Tag 05RY](https://stacks.math.columbia.edu/tag/05RY)
* [Stacks Project, Tag 05S2](https://stacks.math.columbia.edu/tag/05S2)
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits Opposite

namespace Filtration

variable {C : Type u} [Category.{v} C] {X : C} {I : Type*} [Category I]

/-- The filtration of `X` attached to a diagram `D` over `X` whose structure morphisms
`η i : D i ⟶ X` are monomorphisms. -/
public def ofDiagram (D : I ⥤ C) (η : D ⟶ (Functor.const I).obj X) [∀ i, Mono (η.app i)] :
    Filtration X I where
  toMonoOver :=
    { obj i := MonoOver.mk (η.app i)
      map {i j} f := MonoOver.homMk (D.map f) (by simp)
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }

variable (D : I ⥤ C) (η : D ⟶ (Functor.const I).obj X) [∀ i, Mono (η.app i)]

/-- The underlying diagram of `Filtration.ofDiagram D η` is `D`. -/
@[simp]
public lemma ofDiagram_diagram : (ofDiagram D η).diagram = D := rfl

/-- The inclusion of `Filtration.ofDiagram D η` into `X` is `η`. -/
@[simp]
public lemma ofDiagram_ι : (ofDiagram D η).ι = η := rfl

/-- A decreasing `ℤ`-indexed filtration `F` of a homological complex `K` is *degreewise finite* if
for every `n` there are `p` and `q` such that `F^p K^n ⟶ K^n` is an isomorphism and `F^q K^n` is
zero. This is weaker than `Filtration.IsFinite`, where `p` and `q` do not depend on `n`. -/
public abbrev IsDegreewiseFinite {A : Type*} [Category A] [HasZeroMorphisms A] {ι : Type*}
    {c : ComplexShape ι} {K : HomologicalComplex A c} (F : Filtration K ℤᵒᵖ) : Prop :=
  ∀ n : ι, ∃ p q : ℤ, IsIso ((F.ι.app (op p)).f n) ∧ IsZero ((F.obj (op q)).X n)

end Filtration

end CategoryTheory

end
