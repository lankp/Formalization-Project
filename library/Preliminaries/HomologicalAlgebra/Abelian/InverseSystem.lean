/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Abelian/InverseSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Mittag-Leffler condition in abelian categories

An inverse system is a functor `F : ℕᵒᵖ ⥤ C`.

## Main definitions

* `transitionImage`: the image of the transition morphism `F(k) ⟶ F(i)`.
* `IsMittagLefflerCategorical`: for every `i`, these images are equal for all large `k`.

## References

* [Stacks Project, Tag 02N0](https://stacks.math.columbia.edu/tag/02N0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

variable {C : Type*} [Category C] [Abelian C]

/-- The image of the transition morphism `F(k) ⟶ F(i)` of an inverse system, for `i ≤ k`. -/
noncomputable def transitionImage (F : ℕᵒᵖ ⥤ C) (i k : ℕ) (h : i ≤ k) :
    Subobject (F.obj (op i)) :=
  Subobject.mk (image.ι (F.map (homOfLE h).op))

/-- The Mittag-Leffler condition: for every `i` there is `c ≥ i` such that the images of `F(k)`
and of `F(c)` in `F(i)` are equal for all `k ≥ c`. -/
@[stacks 02N0, ega "0 13.1.2" "ℕ-indexed systems", ega "III 4.1.7", sga "4½ Rapport 4.11"]
def IsMittagLefflerCategorical (F : ℕᵒᵖ ⥤ C) : Prop :=
  ∀ i : ℕ, ∃ c : ℕ, ∃ hic : i ≤ c, ∀ k : ℕ, ∀ hck : c ≤ k,
    transitionImage F i k (hic.trans hck) = transitionImage F i c hic
