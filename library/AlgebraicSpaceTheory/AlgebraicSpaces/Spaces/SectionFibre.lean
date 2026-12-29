/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SectionFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Sites.Limits
public import Preliminaries.Tags.StacksAttribute

/-!
# The fibre of a morphism of algebraic spaces over a section

Let `S` be a scheme contained in a big fppf site `B`, let `F₁` and `F₂` be algebraic spaces
over `S`, let `g : F₁ ⟶ F₂` and let `σ : 1 ⟶ F₂` be a section, where `1` is the presheaf of
points of the final object of the big fppf site of `S`. The fibre product `Z = F₁ ×_{F₂} 1`
is again an algebraic space over `S`. This is the case of Stacks 02X2 in which one of the two
factors is the final object.

## Main results

* `CategoryTheory.Limits.isPullback_diag_of_mono`: the diagonal of a subobject is the base
  change of the diagonal of the ambient object.

## References

* [Stacks Project, Tag 02X2](https://stacks.math.columbia.edu/tag/02X2)
* [Stacks Project, Tag 025Y](https://stacks.math.columbia.edu/tag/025Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]

/-- If `m : Z ⟶ Y` is a monomorphism, then the diagonal of `Z` is the base change of the
diagonal of `Y` along `m ⨯ m : Z ⨯ Z ⟶ Y ⨯ Y`. -/
lemma isPullback_diag_of_mono {Z Y : C} (m : Z ⟶ Y) [Mono m] :
    IsPullback m (diag Z) (diag Y) (prod.map m m) := by
  have key : ∀ s : PullbackCone (diag Y) (prod.map m m),
      s.fst = s.snd ≫ prod.fst ≫ m ∧ s.snd ≫ prod.fst = s.snd ≫ prod.snd := by
    intro s
    have h₁ : s.fst = s.snd ≫ prod.fst ≫ m := by simpa using s.condition =≫ prod.fst
    have h₂ : s.fst = s.snd ≫ prod.snd ≫ m := by simpa using s.condition =≫ prod.snd
    exact ⟨h₁, by rw [← cancel_mono m, Category.assoc, Category.assoc, ← h₁, ← h₂]⟩
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp)
    (fun s => s.snd ≫ prod.fst) (fun s => by simp [(key s).1]) (fun s => ?_)
    (fun s l _ hl => by rw [← hl]; simp))
  refine prod.hom_ext ?_ ?_ <;> simp [(key s).2]

end CategoryTheory.Limits

end
