/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentDatumCocycleDiagram.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.DescentDatumResidueInvariants
public import SchemeTheory.Descent.DescentDatumStepThreeToFive
public import SchemeTheory.Descent.DescentDatumUnitCoassoc

/-!
# The cocycle condition on rings of functions

Let `f : X ⟶ S` be a morphism of affine schemes, `(V, φ)` a descent datum relative to `f`, and `E` a
subset of `V`. We write `A = Γ(X)`, `R = Γ(S)`, and `C` for the ring of functions on `E`.

## Main results

* `AlgebraicGeometry.DescentDatum.act_act_pullbackLift`: the cocycle condition on points, for the
  fibre products of schemes.
* `AlgebraicGeometry.DescentDatum.exists_cocycleDiagram_descentAlgebraTransition`: the cocycle
  condition for the rings of functions on `X ×[S] E` and `(X ×[S] E) ×[S] X`.

## References

* [Stacks Project, Tag 023V](https://stacks.math.columbia.edu/tag/023V)
* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.DescentDatum

section Action

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f)

/-- The point `v · x` of `V` is the image of `(v, x)` under the gluing isomorphism and the
projection to `V`. -/
theorem act_left_eq_pullbackLift {T : Over S} (v : T ⟶ (Over.map f).obj D.over)
    (x : T ⟶ Over.mk f) {α : T.left ⟶ D.over.left} {β : T.left ⟶ X}
    (hv : v.left = α) (hx : x.left = β) (h : α ≫ (D.over.hom ≫ f) = β ≫ f) :
    (D.act v x).left =
      pullback.lift α β h ≫ D.transitionPullbackIso.hom ≫
        pullback.snd f (D.over.hom ≫ f) := by
  subst hv
  subst hx
  have hΦ : D.transitionPullbackIso.hom =
      (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).inv ≫
        D.transition.hom.left.left ≫
          (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom := rfl
  have hsnd : (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom ≫
      pullback.snd f (D.over.hom ≫ f) =
      (prod.snd : Over.mk f ⨯ (Over.map f).obj D.over ⟶ _).left :=
    Over.prodLeftIsoPullback_hom_snd _ _
  have hlift : (prod.lift v x).left ≫
      (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).hom =
      pullback.lift v.left x.left h := by
    have hfst := Over.prodLeftIsoPullback_hom_fst ((Over.map f).obj D.over) (Over.mk f)
    have hsnd0 := Over.prodLeftIsoPullback_hom_snd ((Over.map f).obj D.over) (Over.mk f)
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, hfst, ← Over.comp_left, prod.lift_fst]
      exact (pullback.lift_fst v.left x.left h).symm
    · rw [Category.assoc, hsnd0, ← Over.comp_left, prod.lift_snd]
      exact (pullback.lift_snd v.left x.left h).symm
  rw [hΦ, ← hlift, act, gluingAction, Over.comp_left, Over.comp_left,
    Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hsnd]

/-- The cocycle condition `(α · β) · γ = α · γ` for a point `α` of `V` and points `β`, `γ` of `X`,
with the action written with the fibre products of schemes. -/
theorem act_act_pullbackLift {T : Scheme.{u}} (α : T ⟶ D.over.left) (β γ : T ⟶ X)
    (hβ : α ≫ (D.over.hom ≫ f) = β ≫ f) (hγ : α ≫ (D.over.hom ≫ f) = γ ≫ f)
    (hα' : (pullback.lift α β hβ ≫ D.transitionPullbackIso.hom ≫
        pullback.snd f (D.over.hom ≫ f)) ≫ (D.over.hom ≫ f) = γ ≫ f) :
    pullback.lift (pullback.lift α β hβ ≫ D.transitionPullbackIso.hom ≫
          pullback.snd f (D.over.hom ≫ f)) γ hα' ≫
        D.transitionPullbackIso.hom ≫ pullback.snd f (D.over.hom ≫ f) =
      pullback.lift α γ hγ ≫ D.transitionPullbackIso.hom ≫
        pullback.snd f (D.over.hom ≫ f) := by
  have hγβ : γ ≫ f = β ≫ f := hγ.symm.trans hβ
  have key := congrArg Over.Hom.left (D.act_act
    (Over.homMk α hβ : (Over.mk (β ≫ f) : Over S) ⟶ (Over.map f).obj D.over)
    (Over.homMk β rfl : (Over.mk (β ≫ f) : Over S) ⟶ Over.mk f)
    (Over.homMk γ hγβ : (Over.mk (β ≫ f) : Over S) ⟶ Over.mk f))
  have hinner := D.act_left_eq_pullbackLift (T := Over.mk (β ≫ f))
    (Over.homMk α hβ : (Over.mk (β ≫ f) : Over S) ⟶ (Over.map f).obj D.over)
    (Over.homMk β rfl : (Over.mk (β ≫ f) : Over S) ⟶ Over.mk f)
    (α := α) (β := β) rfl rfl hβ
  have houter := D.act_left_eq_pullbackLift (T := Over.mk (β ≫ f))
    (D.act (Over.homMk α hβ : (Over.mk (β ≫ f) : Over S) ⟶ (Over.map f).obj D.over)
      (Over.homMk β rfl : (Over.mk (β ≫ f) : Over S) ⟶ Over.mk f))
    (Over.homMk γ hγβ : (Over.mk (β ≫ f) : Over S) ⟶ Over.mk f)
    (α := pullback.lift α β hβ ≫ D.transitionPullbackIso.hom ≫
      pullback.snd f (D.over.hom ≫ f))
    (β := γ) hinner rfl hα'
  have hsingle := D.act_left_eq_pullbackLift (T := Over.mk (β ≫ f))
    (Over.homMk α hβ : (Over.mk (β ≫ f) : Over S) ⟶ (Over.map f).obj D.over)
    (Over.homMk γ hγβ : (Over.mk (β ≫ f) : Over S) ⟶ Over.mk f)
    (α := α) (β := γ) rfl rfl hγ
  rw [houter, hsingle] at key
  exact key

/-- The coaction `X ×[S] V ⟶ V`, `(x, v) ↦ v · x`, is a morphism over `S`. -/
theorem transitionPullbackIso_inv_comp_pullbackFst_comp :
    D.transitionPullbackIso.inv ≫
        pullback.fst (D.over.hom ≫ f) f ≫ D.over.hom ≫ f =
      pullback.fst f (D.over.hom ≫ f) ≫ f := by
  rw [← Category.assoc (pullback.fst (D.over.hom ≫ f) f), ← Category.assoc,
    D.transitionPullbackIso_inv_comp_pullbackFst]

/-- The inverse of the gluing isomorphism followed by the projection to `V` maps `(x, v)` to
`v · x`. -/
theorem comp_transitionPullbackIso_inv_comp_pullbackFst {T : Scheme.{u}}
    (w : T ⟶ pullback f (D.over.hom ≫ f)) {α : T ⟶ D.over.left} {β : T ⟶ X}
    (hα : w ≫ pullback.snd f (D.over.hom ≫ f) = α)
    (hβ : w ≫ pullback.fst f (D.over.hom ≫ f) = β)
    (hw : α ≫ (D.over.hom ≫ f) = β ≫ f) :
    w ≫ D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f =
      pullback.lift α β hw ≫ D.transitionPullbackIso.hom ≫
        pullback.snd f (D.over.hom ≫ f) := by
  subst hα
  subst hβ
  have hswap : w ≫ (pullbackSymmetry f (D.over.hom ≫ f)).hom =
      pullback.lift (w ≫ pullback.snd f (D.over.hom ≫ f))
        (w ≫ pullback.fst f (D.over.hom ≫ f)) hw := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_fst]
    · rw [Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_snd]
  calc w ≫ D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f
      = (w ≫ (pullbackSymmetry f (D.over.hom ≫ f)).hom) ≫
          D.transitionPullbackIso.hom ≫ pullback.snd f (D.over.hom ≫ f) := by
        rw [D.transitionPullbackIso_inv_eq]
        simp only [Category.assoc, pullbackSymmetry_hom_comp_fst]
    _ = _ := by rw [hswap]

/-- There are morphisms `(X ×[S] V) ×[S] X ⟶ X ×[S] V` given by `(x₁, v, x₂) ↦ (x₂, v · x₁)` and
`(x₁, v, x₂) ↦ (x₂, v)`, and they have the same composite with the coaction. -/
theorem exists_transitionTriple_restrictions :
    ∃ l l' : pullback (pullback.fst f (D.over.hom ≫ f) ≫ f) f ⟶
        pullback f (D.over.hom ≫ f),
      l ≫ pullback.fst f (D.over.hom ≫ f) =
          pullback.snd (pullback.fst f (D.over.hom ≫ f) ≫ f) f ∧
        l ≫ pullback.snd f (D.over.hom ≫ f) =
          pullback.fst (pullback.fst f (D.over.hom ≫ f) ≫ f) f ≫
            D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f ∧
        l' ≫ pullback.fst f (D.over.hom ≫ f) =
          pullback.snd (pullback.fst f (D.over.hom ≫ f) ≫ f) f ∧
        l' ≫ pullback.snd f (D.over.hom ≫ f) =
          pullback.fst (pullback.fst f (D.over.hom ≫ f) ≫ f) f ≫
            pullback.snd f (D.over.hom ≫ f) ∧
        l ≫ D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f =
          l' ≫ D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f := by
  let a := D.over.hom ≫ f
  let π := pullback.fst (pullback.fst f a ≫ f) f
  let ρ := pullback.snd (pullback.fst f a ≫ f) f
  have hπ : π ≫ pullback.fst f a ≫ f = ρ ≫ f := pullback.condition
  have hβ : (π ≫ pullback.snd f a) ≫ a = (π ≫ pullback.fst f a) ≫ f := by
    simp only [Category.assoc]
    exact congrArg (π ≫ ·) pullback.condition.symm
  have hγ : (π ≫ pullback.snd f a) ≫ a = ρ ≫ f := hβ.trans ((Category.assoc _ _ _).trans hπ)
  have hA : (π ≫ D.transitionPullbackIso.inv ≫ pullback.fst a f) ≫ a = ρ ≫ f := by
    rw [Category.assoc, Category.assoc, D.transitionPullbackIso_inv_comp_pullbackFst_comp]
    exact hπ
  have hr1A := D.comp_transitionPullbackIso_inv_comp_pullbackFst π rfl rfl hβ
  have hαA := hA
  rw [hr1A] at hαA
  refine ⟨pullback.lift _ _ hA.symm, pullback.lift _ _ hγ.symm,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
  rw [D.comp_transitionPullbackIso_inv_comp_pullbackFst _
      ((pullback.lift_snd _ _ _).trans hr1A) (pullback.lift_fst _ _ _) hαA,
    D.comp_transitionPullbackIso_inv_comp_pullbackFst _
      (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) hγ]
  exact D.act_act_pullbackLift _ _ _ hβ hγ hαA

end Action

section Diagram

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f) (E : Set D.over.left)
    [Algebra ↥Γ(S, ⊤) ↥Γ(X, ⊤)]
    (hRA : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) = f.appTop)
    [IsAffine S] [IsAffine X] [Flat f] [QuasiSeparatedSpace D.over.left]
    {I : Type u} [Nonempty I] (U : I → D.over.left.Opens)
    (hU : ∀ i, IsCompact (U i : Set D.over.left)) (hE : E = ⋂ i, (U i : Set D.over.left))
    (h₁ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
    (h₂ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E))

include hRA hU hE in
/-- Let `f` be flat, `V` quasi-separated, and `E` an intersection of quasi-compact open subsets with
preimages exchanged by `φ`. There are a pushout `Q₃` of `A` and the ring of functions on `X ×[S] E`
over `R`, and two ring maps to `Q₃` with the values of the cocycle condition on the two factors and
the same composite with the coaction. -/
theorem exists_cocycleDiagram_descentAlgebraTransition :
    ∃ (Q₃ : CommRingCat.{u}) (i₃ : CommRingCat.of ↥Γ(X, ⊤) ⟶ Q₃)
      (j₃ Λ₀ Λ₀' : (pullback f (D.over.hom ≫ f)).sectionsRingOnSubset
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⟶ Q₃),
      IsPushout (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)))
          (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) ≫
            (pullback.fst f (D.over.hom ≫ f)).appTop ≫
              (pullback f (D.over.hom ≫ f)).topToSubset
                (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)) i₃ j₃ ∧
        ((pullback.fst f (D.over.hom ≫ f)).appTop ≫
          (pullback f (D.over.hom ≫ f)).topToSubset
            (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)) ≫ Λ₀ = i₃ ∧
        Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
            (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _) ≫ Λ₀ =
          (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
              (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
            (D.transitionSectionsIso E h₁ h₂).hom) ≫ j₃ ∧
        ((pullback.fst f (D.over.hom ≫ f)).appTop ≫
          (pullback f (D.over.hom ≫ f)).topToSubset
            (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)) ≫ Λ₀' = i₃ ∧
        Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
            (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _) ≫ Λ₀' =
          Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
            (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _) ≫ j₃ ∧
        (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
              (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
            (D.transitionSectionsIso E h₁ h₂).hom) ≫ Λ₀ =
          (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
              (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
            (D.transitionSectionsIso E h₁ h₂).hom) ≫ Λ₀' := by
  obtain ⟨l, l', hl1, hl2, hl1', hl2', hlcoc⟩ := D.exists_transitionTriple_restrictions
  have cl : (⇑(pullback.fst (pullback.fst f (D.over.hom ≫ f) ≫ f) f) ⁻¹'
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)) ⊆
      ⇑l ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) := fun z hz ↦
    (congrArg (fun k : _ ⟶ D.over.left ↦ k z ∈ E) hl2).mpr (h₂ hz)
  have cl' : (⇑(pullback.fst (pullback.fst f (D.over.hom ≫ f) ≫ f) f) ⁻¹'
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)) ⊆
      ⇑l' ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) := fun z hz ↦
    (congrArg (fun k : _ ⟶ D.over.left ↦ k z ∈ E) hl2').mpr hz
  refine ⟨_, _, _, Scheme.sectionsRingOnSubsetMap l _ _ cl,
    Scheme.sectionsRingOnSubsetMap l' _ _ cl',
    D.isPushout_algebraMap_transitionTargetBaseChange E hRA U hU hE, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, Scheme.topToSubset_comp_sectionsRingOnSubsetMap, ← Category.assoc,
      ← Scheme.Hom.comp_appTop, hl1]
  · rw [Scheme.sectionsRingOnSubsetMap_comp, transitionSectionsIso_hom, Category.assoc,
      Scheme.sectionsRingOnSubsetMap_comp]
    exact (Scheme.sectionsRingOnSubsetMap_congr (hl2.trans (Category.assoc _ _ _).symm) ..).trans
      (Scheme.sectionsRingOnSubsetMap_comp ..).symm
  · rw [Category.assoc, Scheme.topToSubset_comp_sectionsRingOnSubsetMap, ← Category.assoc,
      ← Scheme.Hom.comp_appTop, hl1']
  · rw [Scheme.sectionsRingOnSubsetMap_comp, Scheme.sectionsRingOnSubsetMap_comp]
    exact Scheme.sectionsRingOnSubsetMap_congr hl2' _ _ _ _
  · rw [transitionSectionsIso_hom, Category.assoc, Category.assoc,
      Scheme.sectionsRingOnSubsetMap_comp, Scheme.sectionsRingOnSubsetMap_comp]
    exact (Scheme.sectionsRingOnSubsetMap_comp _ _ _ _ _ _ _).trans
      ((Scheme.sectionsRingOnSubsetMap_congr
          ((Category.assoc _ _ _).trans (hlcoc.trans (Category.assoc _ _ _).symm))
          _ _ _ _).trans
        (Scheme.sectionsRingOnSubsetMap_comp _ _ _ _ _ _ _).symm)

end Diagram

end AlgebraicGeometry.DescentDatum
