/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreEmbedding/TerminalPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Base change of a morphism of products over the terminal object

Let `C` be a category with a terminal object and all pullbacks, and write `X × Y` for the pullback
over the terminal object. A morphism `σ : A × B ⟶ D` induces a morphism `(S × A) ×_S (S × B) ⟶ S ×
D` over `S`, and the square of the two is cartesian.
-/

@[expose] public section

open CategoryTheory Limits

namespace DCAG.CategoryTheory.TerminalPullback

universe v u

variable {C : Type u} [Category.{v} C] [HasTerminal C] [HasPullbacks C] (S A B D : C)

/-- `Pair S A B` is the fibre product over `S` of the two products `S × A` and `S × B` taken over
the terminal object, each with its first projection as structure morphism over `S`. -/
noncomputable abbrev Pair : C :=
  pullback (pullback.fst (terminal.from S) (terminal.from A))
    (pullback.fst (terminal.from S) (terminal.from B))

/-! ### The morphism to the product of the two factors -/

/-- The morphism `(S × A) ×_S (S × B) ⟶ A × B` assembled from the two second projections. -/
noncomputable def prodMap : Pair S A B ⟶ pullback (terminal.from A) (terminal.from B) :=
  pullback.lift
    (pullback.fst (pullback.fst (terminal.from S) (terminal.from A))
        (pullback.fst (terminal.from S) (terminal.from B)) ≫
      pullback.snd (terminal.from S) (terminal.from A))
    (pullback.snd (pullback.fst (terminal.from S) (terminal.from A))
        (pullback.fst (terminal.from S) (terminal.from B)) ≫
      pullback.snd (terminal.from S) (terminal.from B))
    (terminal.hom_ext _ _)

/-- The first component of `prodMap` is the projection `(S × A) ×_S (S × B) ⟶ A`. -/
@[reassoc]
theorem prodMap_comp_fst :
    prodMap S A B ≫ pullback.fst (terminal.from A) (terminal.from B) =
      pullback.fst (pullback.fst (terminal.from S) (terminal.from A))
          (pullback.fst (terminal.from S) (terminal.from B)) ≫
        pullback.snd (terminal.from S) (terminal.from A) :=
  pullback.lift_fst _ _ _

/-- The second component of `prodMap` is the projection `(S × A) ×_S (S × B) ⟶ B`. -/
@[reassoc]
theorem prodMap_comp_snd :
    prodMap S A B ≫ pullback.snd (terminal.from A) (terminal.from B) =
      pullback.snd (pullback.fst (terminal.from S) (terminal.from A))
          (pullback.fst (terminal.from S) (terminal.from B)) ≫
        pullback.snd (terminal.from S) (terminal.from B) :=
  pullback.lift_snd _ _ _

/-! ### The base change of a morphism of products -/

variable (σ : pullback (terminal.from A) (terminal.from B) ⟶ D)

/-- The base change to `S` of a morphism `σ : A × B ⟶ D` of products over the terminal object. -/
noncomputable def baseChangeMap :
    Pair S A B ⟶ pullback (terminal.from S) (terminal.from D) :=
  pullback.lift
    (pullback.fst (pullback.fst (terminal.from S) (terminal.from A))
        (pullback.fst (terminal.from S) (terminal.from B)) ≫
      pullback.fst (terminal.from S) (terminal.from A))
    (prodMap S A B ≫ σ) (terminal.hom_ext _ _)

/-- The base change of `σ` is a morphism over `S`. -/
@[reassoc]
theorem baseChangeMap_comp_fst :
    baseChangeMap S A B D σ ≫ pullback.fst (terminal.from S) (terminal.from D) =
      pullback.fst (pullback.fst (terminal.from S) (terminal.from A))
          (pullback.fst (terminal.from S) (terminal.from B)) ≫
        pullback.fst (terminal.from S) (terminal.from A) :=
  pullback.lift_fst _ _ _

/-- The second component of `baseChangeMap` is `prodMap` followed by `σ`. -/
@[reassoc]
theorem baseChangeMap_comp_snd :
    baseChangeMap S A B D σ ≫ pullback.snd (terminal.from S) (terminal.from D) =
      prodMap S A B ≫ σ :=
  pullback.lift_snd _ _ _

/-! ### The cartesian square -/

/-- The lift of a cone over `σ` and the second projection `S × D ⟶ D`. -/
noncomputable def coneLift
    (s : PullbackCone σ (pullback.snd (terminal.from S) (terminal.from D))) :
    s.pt ⟶ Pair S A B :=
  pullback.lift
    (pullback.lift (s.snd ≫ pullback.fst (terminal.from S) (terminal.from D))
      (s.fst ≫ pullback.fst (terminal.from A) (terminal.from B)) (terminal.hom_ext _ _))
    (pullback.lift (s.snd ≫ pullback.fst (terminal.from S) (terminal.from D))
      (s.fst ≫ pullback.snd (terminal.from A) (terminal.from B)) (terminal.hom_ext _ _))
    (by rw [pullback.lift_fst, pullback.lift_fst])

/-- The component of `coneLift` in `S × A` is the lift of the `S`- and `A`-coordinates of `s`. -/
@[reassoc]
theorem coneLift_comp_pair_fst
    (s : PullbackCone σ (pullback.snd (terminal.from S) (terminal.from D))) :
    coneLift S A B D σ s ≫ pullback.fst (pullback.fst (terminal.from S) (terminal.from A))
        (pullback.fst (terminal.from S) (terminal.from B)) =
      pullback.lift (s.snd ≫ pullback.fst (terminal.from S) (terminal.from D))
        (s.fst ≫ pullback.fst (terminal.from A) (terminal.from B)) (terminal.hom_ext _ _) :=
  pullback.lift_fst _ _ _

/-- The component of `coneLift` in `S × B` is the lift of the `S`- and `B`-coordinates of `s`. -/
@[reassoc]
theorem coneLift_comp_pair_snd
    (s : PullbackCone σ (pullback.snd (terminal.from S) (terminal.from D))) :
    coneLift S A B D σ s ≫ pullback.snd (pullback.fst (terminal.from S) (terminal.from A))
        (pullback.fst (terminal.from S) (terminal.from B)) =
      pullback.lift (s.snd ≫ pullback.fst (terminal.from S) (terminal.from D))
        (s.fst ≫ pullback.snd (terminal.from A) (terminal.from B)) (terminal.hom_ext _ _) :=
  pullback.lift_snd _ _ _

/-- `coneLift` followed by `prodMap` is the first leg of the cone `s`. -/
@[reassoc]
theorem coneLift_comp_prodMap
    (s : PullbackCone σ (pullback.snd (terminal.from S) (terminal.from D))) :
    coneLift S A B D σ s ≫ prodMap S A B = s.fst := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, prodMap_comp_fst, coneLift_comp_pair_fst_assoc, pullback.lift_snd]
  · rw [Category.assoc, prodMap_comp_snd, coneLift_comp_pair_snd_assoc, pullback.lift_snd]

/-- `coneLift` followed by `baseChangeMap` is the second leg of the cone `s`. -/
@[reassoc]
theorem coneLift_comp_baseChangeMap
    (s : PullbackCone σ (pullback.snd (terminal.from S) (terminal.from D))) :
    coneLift S A B D σ s ≫ baseChangeMap S A B D σ = s.snd := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, baseChangeMap_comp_fst, coneLift_comp_pair_fst_assoc, pullback.lift_fst]
  · rw [Category.assoc, baseChangeMap_comp_snd, coneLift_comp_prodMap_assoc]
    exact s.condition

/-- A morphism compatible with both legs of the cone `s` is `coneLift`. -/
theorem eq_coneLift
    (s : PullbackCone σ (pullback.snd (terminal.from S) (terminal.from D)))
    (k : s.pt ⟶ Pair S A B) (h₁ : k ≫ prodMap S A B = s.fst)
    (h₂ : k ≫ baseChangeMap S A B D σ = s.snd) :
    k = coneLift S A B D σ s := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_)
  · rw [coneLift_comp_pair_fst, pullback.lift_fst, Category.assoc, ← baseChangeMap_comp_fst,
      ← Category.assoc, h₂]
  · rw [coneLift_comp_pair_fst, pullback.lift_snd, Category.assoc, ← prodMap_comp_fst,
      ← Category.assoc, h₁]
  · rw [coneLift_comp_pair_snd, pullback.lift_fst, Category.assoc, ← pullback.condition,
      ← baseChangeMap_comp_fst, ← Category.assoc, h₂]
  · rw [coneLift_comp_pair_snd, pullback.lift_snd, Category.assoc, ← prodMap_comp_snd,
      ← Category.assoc, h₁]

/-- The square exhibiting `baseChangeMap` as a base change of `σ`: its two verticals are
`baseChangeMap S A B D σ` and `σ`, and its bottom is the second projection `S × D ⟶ D`. -/
theorem isPullback_baseChangeMap :
    IsPullback (prodMap S A B) (baseChangeMap S A B D σ) σ
      (pullback.snd (terminal.from S) (terminal.from D)) := by
  have hcomm : prodMap S A B ≫ σ =
      baseChangeMap S A B D σ ≫ pullback.snd (terminal.from S) (terminal.from D) :=
    (baseChangeMap_comp_snd S A B D σ).symm
  exact IsPullback.of_isLimit' ⟨hcomm⟩ (PullbackCone.IsLimit.mk hcomm (coneLift S A B D σ)
    (coneLift_comp_prodMap S A B D σ) (coneLift_comp_baseChangeMap S A B D σ)
    (fun s k h₁ h₂ ↦ eq_coneLift S A B D σ s k h₁ h₂))

/-- A morphism property stable under base change passes from `σ` to its base change. -/
theorem baseChangeMap_mem (P : MorphismProperty C) [P.IsStableUnderBaseChange]
    (hσ : P σ) : P (baseChangeMap S A B D σ) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (isPullback_baseChangeMap S A B D σ) hσ

/-! ### Changing the base of a product over the terminal object -/

section BaseMap

variable {S S' : C} (A : C) (b : S' ⟶ S)

/-- The morphism `S' × A ⟶ S × A` induced by `b : S' ⟶ S`. -/
noncomputable def baseMap :
    pullback (terminal.from S') (terminal.from A) ⟶
      pullback (terminal.from S) (terminal.from A) :=
  pullback.map _ _ _ _ b (𝟙 A) (𝟙 _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)

/-- `baseMap A b` acts as `b` on the first factor. -/
@[reassoc]
theorem baseMap_comp_fst :
    baseMap A b ≫ pullback.fst (terminal.from S) (terminal.from A) =
      pullback.fst (terminal.from S') (terminal.from A) ≫ b :=
  pullback.lift_fst _ _ _

/-- `baseMap A b` acts as the identity on the second factor `A`. -/
@[reassoc]
theorem baseMap_comp_snd :
    baseMap A b ≫ pullback.snd (terminal.from S) (terminal.from A) =
      pullback.snd (terminal.from S') (terminal.from A) := by
  rw [baseMap, pullback.lift_snd, Category.comp_id]

/-- A product over the terminal object is stable under base change in its first factor: the square
whose two verticals are the first projections and whose bottom is `b` is cartesian. -/
theorem isPullback_baseMap :
    IsPullback (baseMap A b) (pullback.fst (terminal.from S') (terminal.from A))
      (pullback.fst (terminal.from S) (terminal.from A)) b := by
  refine IsPullback.of_isLimit' ⟨baseMap_comp_fst A b⟩
    (PullbackCone.IsLimit.mk (baseMap_comp_fst A b)
      (fun s ↦ pullback.lift (PullbackCone.snd s)
        (PullbackCone.fst s ≫ pullback.snd (terminal.from S) (terminal.from A))
        (terminal.hom_ext _ _)) (fun s ↦ ?_) (fun s ↦ ?_) (fun s k h₁ h₂ ↦ ?_))
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, baseMap_comp_fst, ← Category.assoc, pullback.lift_fst]
      exact (PullbackCone.condition s).symm
    · rw [Category.assoc, baseMap_comp_snd, pullback.lift_snd]
  · exact pullback.lift_fst _ _ _
  · refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst]; exact h₂
    · rw [pullback.lift_snd, ← baseMap_comp_snd A b, ← Category.assoc, h₁]

end BaseMap

end DCAG.CategoryTheory.TerminalPullback
