/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/TransitionSwap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.Scheme.RestrictOpen

/-!
# The gluing isomorphism and the exchange of factors

Let `(V, φ)` be a descent datum relative to `f : X ⟶ S` and `σ` the exchange of the factors of
`X ×[S] X`.

## Main definitions

* `AlgebraicGeometry.DescentDatum.swapTransitionHom`: the pullback `σ^*φ : X ×[S] V ⟶ V ×[S] X`.

## Main results

* `AlgebraicGeometry.DescentDatum.swapTransitionHom_eq_inv`: `σ^*φ = φ⁻¹`.
* `AlgebraicGeometry.DescentDatum.isTransitionInvariant_of_le`: an open subset `W` of `V` is
  invariant if `φ` maps `W ×[S] X` into `X ×[S] W`.

## References

* [Stacks Project, Tag 023V](https://stacks.math.columbia.edu/tag/023V)
* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
-/

@[expose] public section

noncomputable section

universe v u

namespace CategoryTheory.Over

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] {X : C} (Y Z : Over X)
  [HasPullback Y.hom Z.hom] [HasPullback Z.hom Y.hom]
  [HasBinaryProduct Y Z] [HasBinaryProduct Z Y]

/-- The exchange of the factors of a product over `X` is that of the fibre product. -/
lemma prodLeftIsoPullback_braiding :
    (prodLeftIsoPullback Z Y).hom ≫ (pullbackSymmetry Z.hom Y.hom).hom =
      (prod.braiding Z Y).hom.left ≫ (prodLeftIsoPullback Y Z).hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, prodLeftIsoPullback_hom_snd,
      Category.assoc, prodLeftIsoPullback_hom_fst, ← Over.comp_left, prod.braiding_hom,
      prod.lift_fst]
  · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, prodLeftIsoPullback_hom_fst,
      Category.assoc, prodLeftIsoPullback_hom_snd, ← Over.comp_left, prod.braiding_hom,
      prod.lift_snd]

end CategoryTheory.Over

namespace AlgebraicGeometry

open CategoryTheory Limits

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f)

/-! ### The cocycle condition, read fibrewise -/

/-- The cocycle condition for the points `α` of `V` and `β`, `γ` of `X`. -/
lemma cocycle_lift {Z : Over S} (α : Z ⟶ (Over.map f).obj D.over) (β γ : Z ⟶ Over.mk f) :
    prod.lift (prod.lift α β ≫ D.transition.hom.left ≫ prod.snd) γ ≫
        D.transition.hom.left ≫ prod.snd =
      prod.lift α γ ≫ D.transition.hom.left ≫ prod.snd := by
  have h := congrArg (fun g ↦ prod.lift (prod.lift α β) γ ≫ g ≫
    (prod.snd : _ ⟶ (Over.map f).obj D.over)) (D.cocycle () () ())
  simp only [prodMapLastTwo, prodMapFirstThird, prod.associator_hom, prod.associator_inv,
    prod.braiding_hom] at h
  simpa [prod.comp_lift, prod.comp_lift_assoc] using h

/-! ### The swap of the gluing isomorphism -/

/-- The pullback `σ^*φ : X ×[S] V ⟶ V ×[S] X` of the gluing isomorphism along the exchange of the
factors of `X ×[S] X`. -/
def swapTransitionHom :
    Over.mk f ⨯ (Over.map f).obj D.over ⟶ (Over.map f).obj D.over ⨯ Over.mk f :=
  (prod.braiding (Over.mk f) ((Over.map f).obj D.over)).hom ≫ D.transition.hom.left ≫
    (prod.braiding (Over.mk f) ((Over.map f).obj D.over)).hom

/-- The component in `X` of `σ^*φ ∘ φ` is the second projection. -/
lemma transition_comp_swapTransitionHom_snd :
    D.transition.hom.left ≫ D.swapTransitionHom ≫ prod.snd = (prod.snd : _ ⟶ Over.mk f) := by
  simp [swapTransitionHom]

/-- The component in `V` of `σ^*φ ∘ φ` is the first projection. -/
lemma transition_comp_swapTransitionHom_fst :
    D.transition.hom.left ≫ D.swapTransitionHom ≫ prod.fst =
      (prod.fst : _ ⟶ (Over.map f).obj D.over) := by
  have h := D.cocycle_lift (Z := (Over.map f).obj D.over ⨯ Over.mk f) prod.fst prod.snd
    (prod.fst ≫ structureMap f D.over)
  rw [prod.lift_fst_snd] at h
  have hl : (prod.lift prod.fst (prod.fst ≫ structureMap f D.over) :
      (Over.map f).obj D.over ⨯ Over.mk f ⟶ (Over.map f).obj D.over ⨯ Over.mk f) =
      prod.fst ≫ diagLeft f D.over := by
    simp [prod.comp_lift]
  rw [hl, Category.assoc,
    show diagLeft f D.over ≫ D.transition.hom.left ≫ prod.snd = D.diagHom from rfl,
    D.diagHom_eq_id, Category.comp_id] at h
  simpa [swapTransitionHom, prod.comp_lift_assoc] using h

/-- The composite `σ^*φ ∘ φ` is the identity. -/
lemma transition_comp_swapTransitionHom :
    D.transition.hom.left ≫ D.swapTransitionHom = 𝟙 _ := by
  apply prod.hom_ext <;> simp [D.transition_comp_swapTransitionHom_fst,
    D.transition_comp_swapTransitionHom_snd]

/-- The pullback `σ^*φ` of the gluing isomorphism is `φ⁻¹`. -/
theorem swapTransitionHom_eq_inv : D.swapTransitionHom = D.transition.inv.left :=
  calc D.swapTransitionHom
      = (D.transition.inv.left ≫ D.transition.hom.left) ≫ D.swapTransitionHom := by
        rw [← Over.comp_left, D.transition.inv_hom_id, Over.id_left, Category.id_comp]
    _ = D.transition.inv.left := by
        rw [Category.assoc, D.transition_comp_swapTransitionHom, Category.comp_id]

/-! ### The identity on the literal fibre products -/

/-- The equality `σ^*φ = φ⁻¹` on the fibre products of schemes. -/
theorem transitionPullbackIso_inv_eq :
    D.transitionPullbackIso.inv =
      (pullbackSymmetry f (D.over.hom ≫ f)).hom ≫ D.transitionPullbackIso.hom ≫
        (pullbackSymmetry f (D.over.hom ≫ f)).hom := by
  have hinv : D.transitionPullbackIso.inv =
      (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).inv ≫
        D.transition.inv.left.left ≫
          (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).hom := by
    simp [transitionPullbackIso, DescentData.gluingPullbackIso]
  have hhom : D.transitionPullbackIso.hom =
      (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).inv ≫
        D.transition.hom.left.left ≫
          (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom := rfl
  have hsym : (pullbackSymmetry f (D.over.hom ≫ f)).hom =
      (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).inv ≫
        (prod.braiding (Over.mk f) ((Over.map f).obj D.over)).hom.left ≫
          (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).hom := by
    exact (Iso.eq_inv_comp _).mpr (Over.prodLeftIsoPullback_braiding ..)
  rw [hinv, hhom, hsym, ← D.swapTransitionHom_eq_inv, swapTransitionHom]
  simp only [Over.comp_left, Category.assoc, Iso.hom_inv_id_assoc]

/-! ### The inclusion implies the equality -/

variable (W : D.over.left.Opens)

/-- An open subset `W` of `V` is invariant if the gluing isomorphism maps `W ×[S] X` into
`X ×[S] W`. -/
theorem isTransitionInvariant_of_le
    (hle : D.transitionPullbackIso.hom ''ᵁ (pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ W) ≤
      pullback.snd f (D.over.hom ≫ f) ⁻¹ᵁ W) :
    D.IsTransitionInvariant W := by
  have hswap : ∀ y : ↥(pullback f (D.over.hom ≫ f)), pullback.fst (D.over.hom ≫ f) f
      ((pullbackSymmetry f (D.over.hom ≫ f)).hom y) = pullback.snd f (D.over.hom ≫ f) y :=
    fun y ↦ by rw [← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_fst]
  refine le_antisymm hle fun z hz ↦ ?_
  have hz' : pullback.fst (D.over.hom ≫ f) f
      ((pullbackSymmetry f (D.over.hom ≫ f)).hom z) ∈ W := by rw [hswap]; exact hz
  have hmem : pullback.snd f (D.over.hom ≫ f)
      (D.transitionPullbackIso.hom ((pullbackSymmetry f (D.over.hom ≫ f)).hom z)) ∈ W :=
    hle ⟨_, hz', rfl⟩
  refine ⟨D.transitionPullbackIso.inv z, ?_, ?_⟩
  · change pullback.fst (D.over.hom ≫ f) f (D.transitionPullbackIso.inv z) ∈ W
    rw [D.transitionPullbackIso_inv_eq]
    simpa only [Scheme.Hom.comp_apply, hswap] using hmem
  · exact (Scheme.homeoOfIso D.transitionPullbackIso).apply_symm_apply z

end DescentDatum

end AlgebraicGeometry
