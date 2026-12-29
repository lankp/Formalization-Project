/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/EssentiallyConstant/ProObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.EssentiallyConstant.IndObject

/-!
# Essentially constant pro-objects

For a diagram `M : I ⥤ C` indexed by a *cofiltered* category `I`, this file characterises when
`M` is an *essentially constant pro-object*, i.e. when the formal cofiltered limit that `M`
represents is already represented by a single object `X` of `C`. The four equivalent conditions
are

1. `IsEssentiallyConstantPro M`: there are a cone `c` with apex `X`, an index `i`
   and a morphism `s : M i ⟶ X` splitting the projection `p_i` (so
   `p_i ≫ s = 𝟙 X`) which is cofinal, in the sense that for every `j` some
   transition map into `M j` factors as a transition map into `M i` followed by
   `s ≫ p_j`;
2. there is a cone `c` with apex `X` for which the canonical comparison
   `colim_{i ∈ Iᵒᵖ} Mor(M_i, W) → Mor(X, W)` is bijective for every `W`;
3. the same, for a cone that is in addition a limit cone;
4. there are `X`, an index `i` and a morphism `s : M i ⟶ X` for which the reverse
   map `Mor(X, W) → colim_j Mor(M_j, W)`, `h ↦ [s ≫ h]`, is bijective for every
   `W`.

Conditions (2), (3), (4) are *defined* as the corresponding ind-object conditions of
`EssentiallyConstantInd` applied to `M.op : Iᵒᵖ ⥤ Cᵒᵖ`. Unfolding the opposites turns them into
the displayed statements: a cocone on `M.op` is a cone on `M`, an object `W : Cᵒᵖ` is an object of
`C`, and `Mor_{Cᵒᵖ}(op W, op M_i) = Mor_C(M_i, W)`, so
`EssentiallyConstantInd.homDiagram M.op (op W)` is the `Iᵒᵖ`-indexed diagram `i ↦ Mor(M_i, W)` and
`EssentiallyConstantInd.homComparison M.op c.op (op W)` is the comparison
`colim_i Mor(M_i, W) → Mor(c.pt, W)`.

In cases (2), (3), (4) the object `X` is moreover a value of the essentially constant system:
see `isEssentiallyConstantWith_of_bijective_homComparison` and
`isEssentiallyConstantWith_of_bijective_homComparisonInv`.

## Implementation notes

Condition (1) mentions no limit, so `IsEssentiallyConstantWith` and the two lemmas
`isEssentiallyConstantWith_op` and `isEssentiallyConstantWith_of_op`, which move a witness across
`Cone.op` / `Cocone.unop`, are stated for an arbitrary index category. Conditions (2), (3), (4)
and their equivalence keep `I : Type v` with `SmallCategory I`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.EssentiallyConstantPro

universe v' u' v u

section ArbitraryIndex

variable {C : Type u} [Category.{v} C] {I : Type u'} [Category.{v'} I]

section Witness

variable {J : Type*} [Category J]

/-- `M` is essentially constant as a pro-object with value `c.pt`, with respect to
the cone `c`, witnessed by an index `i` and a morphism `s : M i ⟶ c.pt`, if `s`
splits the projection `p_i` and is cofinal. -/
structure IsEssentiallyConstantWith (M : J ⥤ C) (c : Cone M) (i : J)
    (s : M.obj i ⟶ c.pt) : Prop where
  /-- `s ∘ p_i = id_X`. -/
  retraction : c.π.app i ≫ s = 𝟙 c.pt
  /-- For each `j`, the composite `M_k → M_i → X → M_j` is a transition map of the
  diagram for a suitable `k`. -/
  cofinal : ∀ j : J, ∃ (k : J) (σ : k ⟶ i) (τ : k ⟶ j),
      M.map τ = M.map σ ≫ s ≫ c.π.app j

end Witness

/-- `M` is an *essentially constant pro-object* if there exist a cone `c`, an
index `i`, and a morphism `s : M i ⟶ c.pt` witnessing it. -/
@[stacks 05PU "(2), cofiltered case: the predicate that M is essentially constant"]
def IsEssentiallyConstantPro (M : I ⥤ C) : Prop :=
  ∃ (c : Cone M) (i : I) (s : M.obj i ⟶ c.pt), IsEssentiallyConstantWith M c i s

/-! ### Duality for condition (1) -/

/-- Opposite of an essential-constancy witness for a pro-object: it becomes one
for the ind-object `M.op` on the opposite cocone. -/
theorem isEssentiallyConstantWith_op {M : I ⥤ C} {c : Cone M} {i : I}
    {s : M.obj i ⟶ c.pt} (hs : IsEssentiallyConstantWith M c i s) :
    EssentiallyConstantInd.IsEssentiallyConstantWith M.op c.op (op i) s.op where
  retraction := by
    simpa [← op_comp] using congrArg Quiver.Hom.op hs.retraction
  cofinal := by
    intro j
    obtain ⟨k, σ, τ, hkστ⟩ := hs.cofinal j.unop
    refine ⟨op k, σ.op, τ.op, ?_⟩
    simpa [← op_comp] using congrArg Quiver.Hom.op hkστ

/-- Unopposite of an essential-constancy witness for the ind-object `M.op`: it
becomes one for the pro-object `M` on the underlying cone. -/
theorem isEssentiallyConstantWith_of_op {M : I ⥤ C} {t : Cocone M.op} {i : Iᵒᵖ}
    {r : t.pt ⟶ M.op.obj i}
    (hr : EssentiallyConstantInd.IsEssentiallyConstantWith M.op t i r) :
    IsEssentiallyConstantWith M t.unop i.unop r.unop where
  retraction := by
    simpa [← unop_comp] using congrArg Quiver.Hom.unop hr.retraction
  cofinal := by
    intro j
    obtain ⟨k, σ, τ, hkστ⟩ := hr.cofinal (op j)
    refine ⟨k.unop, σ.unop, τ.unop, Quiver.Hom.op_inj ?_⟩
    simpa [op_comp] using hkστ

/-- `M` is an essentially constant pro-object if and only if `M.op` is an essentially constant
ind-object. -/
theorem isEssentiallyConstantPro_iff_op (M : I ⥤ C) :
    IsEssentiallyConstantPro M ↔ EssentiallyConstantInd.IsEssentiallyConstantInd M.op := by
  constructor
  · rintro ⟨c, i, s, hs⟩
    exact ⟨c.op, op i, s.op, isEssentiallyConstantWith_op hs⟩
  · rintro ⟨t, i, r, hr⟩
    exact ⟨t.unop, i.unop, r.unop, isEssentiallyConstantWith_of_op hr⟩

end ArbitraryIndex

end CategoryTheory.EssentiallyConstantPro
