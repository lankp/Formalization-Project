/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/EssentiallyConstant/IndObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.Tactic.TFAE
public import Preliminaries.Tags.StacksAttribute

/-!
# Essentially constant ind-objects

Let `M : I ⥤ C` be a diagram indexed by a filtered category `I`. Stacks 05PY
characterises when `M` is an *essentially constant ind-object*, i.e. when the
formal filtered colimit that `M` represents is already represented by a single
object `X` of `C`. Four descriptions are shown to agree:

1. `IsEssentiallyConstantInd M`: there are a cocone `t` with apex `X`, an index
   `i` and a morphism `r : X ⟶ M i` splitting the coprojection `c_i` (that is,
   `r ≫ c_i = 𝟙 X`) which is cofinal, in the sense that for every `j` some
   transition map out of `M j` factors as `c_j ≫ r` followed by a transition map
   out of `M i`.
2. `HasCoconeWithBijectiveHomComparison M`: there is a cocone `t` with apex `X`
   for which the canonical comparison map
   `homComparison : colim_i Mor(W, M_i) → Mor(W, X)` is bijective for every `W`.
3. `HasColimitWithBijectiveHomComparison M`: the same, for a cocone that is in
   addition a colimit cocone.
4. `HasCoreflectionWithBijectiveHomComparison M`: there are `X`, an index `i` and
   a morphism `r : X ⟶ M i` for which the map
   `homComparisonInv : Mor(W, X) → colim_j Mor(W, M_j)`, `h ↦ [h ≫ r]`, is
   bijective for every `W`.

The diagram of Hom-sets used in (2), (3), (4) is
`homDiagram M W = M ⋙ coyoneda.obj (op W) : I ⥤ Type v`.

In cases (2), (3), (4) the object `X` is moreover a value of the essentially constant system:
see `isEssentiallyConstantWith_of_bijective_homComparison` and
`isEssentiallyConstantWith_of_bijective_homComparisonInv`.

## Implementation notes

Condition (1) mentions no colimit, so `IsEssentiallyConstantWith` and `IsEssentiallyConstantInd`
are stated for an arbitrary index category `I : Type u'` with `Category.{v'} I`. From
`homDiagram` onwards the index category is small, `I : Type v` with `SmallCategory I`, so that the
colimit of `homDiagram M W` exists in `Type v`.

Condition (1) is phrased with a bare cocone rather than a colimit cocone. This is not a weakening:
by `IsEssentiallyConstantWith.isColimit` a cocone carrying such a witness is a colimit cocone.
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

/-- `M` is an *essentially constant ind-object* if there exist a cocone `t`, an
index `i`, and a morphism `r : t.pt ⟶ M i` witnessing it. -/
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
