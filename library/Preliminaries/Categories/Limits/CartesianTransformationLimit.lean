/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Limits/CartesianTransformationLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Limits along a cartesian natural transformation

Let `α : E ⟶ D` be a natural transformation of cofiltered diagrams whose naturality squares are
cartesian. Then `lim E = E j ×_{D j} lim D` for every `j`: a cone on `E` that is cartesian over a
limit cone of `D` is a limit cone, and conversely. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Limits

section Cone

variable {J : Type w} [Category J] [IsCofiltered J] {C : Type u} [Category.{v} C]
  {D E : J ⥤ C} (α : E ⟶ D)
  (hα : ∀ {a b : J} (g : a ⟶ b), IsPullback (E.map g) (α.app a) (α.app b) (D.map g))
  {cD : Cone D} (hD : IsLimit cD) (cE : Cone E) (β : cE.pt ⟶ cD.pt)
  (hcart : ∀ j, IsPullback (cE.π.app j) β (α.app j) (cD.π.app j))

include hα hD hcart in
/-- Let `α : E ⟶ D` have cartesian naturality squares. A cone on `E` that is cartesian over a limit
cone of `D` is a limit cone. -/
noncomputable def isLimitOfCartesian : IsLimit cE :=
  let j₀ : J := (IsCofiltered.nonempty (C := J)).some
  let lift (s : Cone E) : s.pt ⟶ cE.pt :=
    (hcart j₀).lift (s.π.app j₀) (hD.lift ((Cone.postcompose α).obj s)) (by simp [hD.fac])
  have lift₀ (s : Cone E) : lift s ≫ cE.π.app j₀ = s.π.app j₀ := (hcart j₀).lift_fst _ _ _
  have liftβ (s : Cone E) : lift s ≫ β = hD.lift ((Cone.postcompose α).obj s) :=
    (hcart j₀).lift_snd _ _ _
  have hβ (j : J) : cE.π.app j ≫ α.app j = β ≫ cD.π.app j := (hcart j).w
  { lift := lift
    fac := fun s j ↦ by
      have key : lift s ≫ cE.π.app (IsCofiltered.min j j₀) = s.π.app (IsCofiltered.min j j₀) := by
        refine (hα (IsCofiltered.minToRight j j₀)).hom_ext ?_ ?_
        · rw [Category.assoc, cE.w, lift₀, s.w]
        · rw [Category.assoc, hβ, reassoc_of% liftβ, hD.fac]
          simp
      rw [← cE.w (IsCofiltered.minToLeft j j₀), reassoc_of% key, s.w]
    uniq := fun s m hm ↦ by
      refine (hcart j₀).hom_ext (by rw [lift₀, hm]) (hD.hom_ext fun j ↦ ?_)
      rw [liftβ, hD.fac, Category.assoc, ← hβ, reassoc_of% hm]
      simp }

end Cone

section Stage

variable {J : Type w} [Category.{w} J] [IsCofiltered J] {C : Type u} [Category.{v} C]
  {D E : J ⥤ C} (α : E ⟶ D)
  (hα : ∀ {a b : J} (g : a ⟶ b), IsPullback (E.map g) (α.app a) (α.app b) (D.map g))
  {cE : Cone E} (hE : IsLimit cE) {cD : Cone D} (hD : IsLimit cD) (β : cE.pt ⟶ cD.pt)
  (hβ : ∀ j, cE.π.app j ≫ α.app j = β ≫ cD.π.app j)

/-- For `α : E ⟶ D` with cartesian naturality squares, a commutative square over `α.app j` and a leg
of a cone of `D` gives a morphism to `E.obj k.left` for every `k` over `j`. -/
private noncomputable def overLift {j : J} (s : PullbackCone (α.app j) (cD.π.app j)) (k : Over j) :
    s.pt ⟶ E.obj k.left :=
  (hα k.hom).lift s.fst (s.snd ≫ cD.π.app k.left)
    (by rw [Category.assoc, cD.w, ← s.condition])

omit [IsCofiltered J] in
private theorem overLift_fst {j : J} (s : PullbackCone (α.app j) (cD.π.app j)) (k : Over j) :
    overLift α hα s k ≫ E.map k.hom = s.fst := IsPullback.lift_fst _ _ _ _

omit [IsCofiltered J] in
private theorem overLift_snd {j : J} (s : PullbackCone (α.app j) (cD.π.app j)) (k : Over j) :
    overLift α hα s k ≫ α.app k.left = s.snd ≫ cD.π.app k.left := IsPullback.lift_snd _ _ _ _

/-- The cone with the legs `overLift`. -/
private noncomputable def coneOver {j : J} (s : PullbackCone (α.app j) (cD.π.app j)) :
    Cone (Over.forget j ⋙ E) where
  pt := s.pt
  π :=
    { app := overLift α hα s
      naturality k k' h := by
        dsimp
        refine (hα k'.hom).hom_ext ?_ ?_
        · rw [Category.id_comp, overLift_fst, Category.assoc, ← E.map_comp, Over.w h, overLift_fst]
        · rw [Category.id_comp, overLift_snd, Category.assoc, α.naturality, ← Category.assoc,
            overLift_snd, Category.assoc, cD.w] }

include hα hE hD hβ in
/-- If `α : E ⟶ D` has cartesian naturality squares and `β : lim E ⟶ lim D` is the induced map, then
`lim E = E j ×_{D j} lim D` for every `j`. -/
theorem isPullback_of_isLimit_of_cartesian (j : J) :
    IsPullback (cE.π.app j) β (α.app j) (cD.π.app j) := by
  have hE' : IsLimit (cE.whisker (Over.forget j)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget j) cE).symm hE
  have hD' : IsLimit (cD.whisker (Over.forget j)) :=
    (Functor.Initial.isLimitWhiskerEquiv (Over.forget j) cD).symm hD
  let lift (s : PullbackCone (α.app j) (cD.π.app j)) : s.pt ⟶ cE.pt := hE'.lift (coneOver α hα s)
  have hfac (s : PullbackCone (α.app j) (cD.π.app j)) (k : Over j) :
      lift s ≫ cE.π.app k.left = overLift α hα s k := hE'.fac _ k
  refine ⟨⟨hβ j⟩, ⟨PullbackCone.IsLimit.mk _ lift
    (fun s ↦ ?_) (fun s ↦ hD'.hom_ext fun k ↦ ?_)
    (fun s m hm₁ hm₂ ↦ hE'.hom_ext fun k ↦ ?_)⟩⟩
  · have h := overLift_fst α hα s (Over.mk (𝟙 j))
    simp only [Over.mk_left, Over.mk_hom, CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact (hfac s (Over.mk (𝟙 j))).trans h
  · change (lift s ≫ β) ≫ cD.π.app k.left = s.snd ≫ cD.π.app k.left
    rw [Category.assoc, ← hβ, ← Category.assoc, hfac, overLift_snd]
  · change m ≫ cE.π.app k.left = lift s ≫ cE.π.app k.left
    rw [hfac]
    refine (hα k.hom).hom_ext ?_ ?_
    · rw [Category.assoc, cE.w, hm₁, overLift_fst]
    · rw [overLift_snd, Category.assoc, hβ, ← Category.assoc, hm₂]

end Stage

end CategoryTheory.Limits

end
