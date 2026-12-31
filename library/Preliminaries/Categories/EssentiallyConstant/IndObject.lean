/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/EssentiallyConstant/IndObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.Tactic.TFAE
public import Preliminaries.Tags.StacksAttribute

/-!
# Essentially constant ind-objects

A diagram `M : I ⥤ C` indexed by a filtered category is an *essentially constant ind-object* if the
formal filtered colimit of `M` is represented by an object `X` of `C`: there are a cocone `t` with
apex `X`, an index `i` and a morphism `r : X ⟶ M i` that splits the coprojection `c_i`, that is
`r ≫ c_i = 𝟙 X`, and is cofinal: for every `j`, some transition map out of `M j` is `c_j ≫ r`
followed by a transition map out of `M i`. The cocone `t` is then a colimit cocone.

## Main definitions

* `CategoryTheory.EssentiallyConstantInd.IsEssentiallyConstantWith`: the conditions on `t`, `i`, `r`
* `CategoryTheory.EssentiallyConstantInd.IsEssentiallyConstantInd`: such `t`, `i` and `r` exist
* `CategoryTheory.EssentiallyConstantInd.IsEssentiallyConstantWith.isColimit`: `t` is a colimit
  cocone

## References

* [Stacks Project, Tag 05PU](https://stacks.math.columbia.edu/tag/05PU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.EssentiallyConstantInd

universe v' u' v u

section ArbitraryIndex

variable {C : Type u} [Category.{v} C] {I : Type u'} [Category.{v'} I]

section Witness

variable {J : Type*} [Category J]

/-- `M` is essentially constant as an ind-object with value `t.pt`, with respect
to the cocone `t`, witnessed by an index `i` and a morphism `r : t.pt ⟶ M i`, if
`r` splits the coprojection `c_i` and is cofinal. -/
@[stacks_fixed 05PU "(1), filtered case, conditions (a) and (b) with value t.pt", sga "4 I 8.4.4"]
structure IsEssentiallyConstantWith (M : J ⥤ C) (t : Cocone M) (i : J)
    (r : t.pt ⟶ M.obj i) : Prop where
  /-- `c_i ∘ r = id_X`. -/
  retraction : r ≫ t.ι.app i = 𝟙 t.pt
  /-- For each `j`, the composite `M_j → X → M_i → M_k` is a transition map of the
  diagram for a suitable `k`. -/
  cofinal : ∀ j : J, ∃ (k : J) (σ : i ⟶ k) (τ : j ⟶ k),
      M.map τ = t.ι.app j ≫ r ≫ M.map σ

end Witness

/-- A filtered diagram `M` is an *essentially constant ind-object* if there are a cocone `t`, an
index `i` and a morphism `t.pt ⟶ M i` with `IsEssentiallyConstantWith M t i r`. -/
@[stacks 05PU "(1), filtered case: the predicate that M is essentially constant",
  sga "4 I 8.4.4",
  sga "4 I 8.7.1.7"]
def IsEssentiallyConstantInd (M : I ⥤ C) : Prop :=
  ∃ (t : Cocone M) (i : I) (r : t.pt ⟶ M.obj i), IsEssentiallyConstantWith M t i r

/-- A cocone carrying an essential-constancy witness is a colimit cocone. -/
@[sga "4 I 8.7.1.7" "partial"]
def IsEssentiallyConstantWith.isColimit {M : I ⥤ C} {t : Cocone M} {i : I}
    {r : t.pt ⟶ M.obj i} (hr : IsEssentiallyConstantWith M t i r) : IsColimit t where
  desc s := r ≫ s.ι.app i
  fac s j := by
    obtain ⟨k, σ, τ, hkτ⟩ := hr.cofinal j
    rw [← s.w τ, hkτ, ← s.w σ]
    simp only [Category.assoc]
  uniq s u hu := by
    rw [← Category.id_comp u, ← hr.retraction, Category.assoc, hu i]

end ArbitraryIndex

end CategoryTheory.EssentiallyConstantInd
