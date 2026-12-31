/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/EssentiallyConstant/ProObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.EssentiallyConstant.IndObject

/-!
# Essentially constant pro-objects

Let `M : I ⥤ C` be a diagram on a cofiltered category. It is an essentially constant pro-object if
there are a cone with apex `X` and projections `pⱼ`, an index `i` and a morphism `s : M i ⟶ X` with
`pᵢ ≫ s = 𝟙 X` such that for every `j` a transition map `M k ⟶ M j` is the composite of a transition
map `M k ⟶ M i` with `s ≫ pⱼ`. This is equivalent to each of the following conditions.

* There is a cone with apex `X` such that `colimᵢ Mor(Mᵢ, W) ⟶ Mor(X, W)` is bijective for every
  `W`.
* There is a limit cone with this property.
* There are `X`, `i` and `s : M i ⟶ X` such that `Mor(X, W) ⟶ colimⱼ Mor(Mⱼ, W)`, `h ↦ [s ≫ h]`, is
  bijective for every `W`.

The object `X` is then a value of the pro-object. The last three conditions are those for the
ind-object `M.op`. -/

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

/-- The opposite of a presentation of `M` as an essentially constant pro-object is a presentation of
`M.op` as an essentially constant ind-object. -/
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

/-- A presentation of `M.op` as an essentially constant ind-object gives one of `M` as an
essentially constant pro-object. -/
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
