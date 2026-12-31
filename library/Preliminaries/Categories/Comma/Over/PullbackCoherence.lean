/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Comma/Over/PullbackCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Comma.Over.Pullback
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The cocycle law for `Over.pullback`

If compositors `L₀₁ ⋙ L₁₂ ⟶ L₀₂` of left adjoints satisfy the associativity cocycle law, so do their
mates `R₂₀ ⟶ R₂₁ ⋙ R₁₀`. This gives the cocycle law for `CategoryTheory.Over.pullbackComp`, the mate
of `CategoryTheory.Over.mapComp`. -/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace CategoryTheory.Adjunction

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]

section

variable {L₀₁ : A ⥤ B} {R₁₀ : B ⥤ A} {L₁₂ : B ⥤ C} {R₂₁ : C ⥤ B}
  {L₀₂ : A ⥤ C} {R₂₀ : C ⥤ A}
  (adj₀₁ : L₀₁ ⊣ R₁₀) (adj₁₂ : L₁₂ ⊣ R₂₁) (adj₀₂ : L₀₂ ⊣ R₂₀)

/-- The mate `R₂₀ ⟶ R₂₁ ⋙ R₁₀` of a compositor `L₀₁ ⋙ L₁₂ ⟶ L₀₂` of left adjoints. -/
def rightAdjointCompNatTrans (τ : L₀₁ ⋙ L₁₂ ⟶ L₀₂) : R₂₀ ⟶ R₂₁ ⋙ R₁₀ :=
  conjugateEquiv adj₀₂ (adj₀₁.comp adj₁₂) τ

end

variable {L₀₁ : A ⥤ B} {R₁₀ : B ⥤ A} {L₁₂ : B ⥤ C} {R₂₁ : C ⥤ B}
  {L₂₃ : C ⥤ D} {R₃₂ : D ⥤ C} {L₀₂ : A ⥤ C} {R₂₀ : C ⥤ A}
  {L₁₃ : B ⥤ D} {R₃₁ : D ⥤ B} {L₀₃ : A ⥤ D} {R₃₀ : D ⥤ A}
  (adj₀₁ : L₀₁ ⊣ R₁₀) (adj₁₂ : L₁₂ ⊣ R₂₁) (adj₂₃ : L₂₃ ⊣ R₃₂)
  (adj₀₂ : L₀₂ ⊣ R₂₀) (adj₁₃ : L₁₃ ⊣ R₃₁) (adj₀₃ : L₀₃ ⊣ R₃₀)

/-- If four compositors of left adjoints satisfy the cocycle law, so do their mates. -/
theorem rightAdjointCompNatTrans_assoc
    (τ₀₁₂ : L₀₁ ⋙ L₁₂ ⟶ L₀₂) (τ₁₂₃ : L₁₂ ⋙ L₂₃ ⟶ L₁₃)
    (τ₀₁₃ : L₀₁ ⋙ L₁₃ ⟶ L₀₃) (τ₀₂₃ : L₀₂ ⋙ L₂₃ ⟶ L₀₃)
    (h : whiskerRight τ₀₁₂ L₂₃ ≫ τ₀₂₃ =
      (associator L₀₁ L₁₂ L₂₃).hom ≫ whiskerLeft L₀₁ τ₁₂₃ ≫ τ₀₁₃) :
    rightAdjointCompNatTrans adj₀₂ adj₂₃ adj₀₃ τ₀₂₃ ≫
        whiskerLeft R₃₂ (rightAdjointCompNatTrans adj₀₁ adj₁₂ adj₀₂ τ₀₁₂) =
      rightAdjointCompNatTrans adj₀₁ adj₁₃ adj₀₃ τ₀₁₃ ≫
        whiskerRight (rightAdjointCompNatTrans adj₁₂ adj₂₃ adj₁₃ τ₁₂₃) R₁₀ ≫
          (associator R₃₂ R₂₁ R₁₀).hom := by
  have key := congrArg (conjugateEquiv adj₀₃ ((adj₀₁.comp adj₁₂).comp adj₂₃)) h
  rw [← conjugateEquiv_comp adj₀₃ (adj₀₂.comp adj₂₃) ((adj₀₁.comp adj₁₂).comp adj₂₃)
      τ₀₂₃ (whiskerRight τ₀₁₂ L₂₃),
    conjugateEquiv_whiskerRight adj₀₂ (adj₀₁.comp adj₁₂) adj₂₃ τ₀₁₂] at key
  rw [← conjugateEquiv_comp adj₀₃ (adj₀₁.comp (adj₁₂.comp adj₂₃))
      ((adj₀₁.comp adj₁₂).comp adj₂₃) (whiskerLeft L₀₁ τ₁₂₃ ≫ τ₀₁₃)
      (associator L₀₁ L₁₂ L₂₃).hom,
    conjugateEquiv_associator_hom adj₀₁ adj₁₂ adj₂₃,
    ← conjugateEquiv_comp adj₀₃ (adj₀₁.comp adj₁₃) (adj₀₁.comp (adj₁₂.comp adj₂₃))
      τ₀₁₃ (whiskerLeft L₀₁ τ₁₂₃),
    conjugateEquiv_whiskerLeft adj₁₃ (adj₁₂.comp adj₂₃) adj₀₁ τ₁₂₃] at key
  simpa only [rightAdjointCompNatTrans, Category.assoc] using key

end CategoryTheory.Adjunction

namespace CategoryTheory.Over

open CategoryTheory.Adjunction

universe v u

variable {T : Type u} [Category.{v} T]

/-- Base change along equal morphisms, as the mate of `CategoryTheory.Over.mapCongr`. -/
noncomputable def pullbackCongr' {X Y : T} {a b : X ⟶ Y} (e : a = b) [HasPullbacksAlong a]
    [HasPullbacksAlong b] : pullback b ≅ pullback a :=
  conjugateIsoEquiv (mapPullbackAdj b) (mapPullbackAdj a) (Over.mapCongr a b e)

/-- `CategoryTheory.Over.pullbackComp` is the mate of `CategoryTheory.Over.mapComp`. -/
theorem pullbackComp_hom {W X Y : T} (f : W ⟶ X) (g : X ⟶ Y) [HasPullbacksAlong f]
    [HasPullbacksAlong g] :
    (pullbackComp f g).hom =
      rightAdjointCompNatTrans (mapPullbackAdj f) (mapPullbackAdj g)
        (mapPullbackAdj (f ≫ g)) (Over.mapComp f g).inv :=
  rfl

/-- The cocycle law for `CategoryTheory.Over.mapComp`: the two comparisons of
`map f ⋙ map g ⋙ map h` with `map (f ≫ g ≫ h)` agree. -/
theorem mapComp_assoc {W X Y Z : T} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    whiskerRight (Over.mapComp f g).inv (map h) ≫
        (Over.mapComp (f ≫ g) h).inv ≫ (Over.mapCongr _ _ (Category.assoc f g h)).hom =
      (associator (map f) (map g) (map h)).hom ≫
        whiskerLeft (map f) (Over.mapComp g h).inv ≫ (Over.mapComp f (g ≫ h)).inv := by
  ext A
  simp [Over.mapComp, Over.mapCongr]

/-- The cocycle law for `CategoryTheory.Over.pullbackComp`: the two comparisons of
`pullback (f ≫ g ≫ h)` with `pullback h ⋙ pullback g ⋙ pullback f` agree. -/
@[sga "4 VI 6.1.2" "special case"]
theorem pullbackComp_assoc' {W X Y Z : T} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    [HasPullbacksAlong f] [HasPullbacksAlong g] [HasPullbacksAlong h]
    [HasPullbacksAlong (f ≫ g)] [HasPullbacksAlong (g ≫ h)]
    [HasPullbacksAlong ((f ≫ g) ≫ h)] [HasPullbacksAlong (f ≫ g ≫ h)] :
    (pullbackCongr' (Category.assoc f g h)).hom ≫ (pullbackComp (f ≫ g) h).hom ≫
        whiskerLeft (pullback h) (pullbackComp f g).hom =
      (pullbackComp f (g ≫ h)).hom ≫
        whiskerRight (pullbackComp g h).hom (pullback f) ≫
          (associator (pullback h) (pullback g) (pullback f)).hom := by
  have key := rightAdjointCompNatTrans_assoc (mapPullbackAdj f) (mapPullbackAdj g)
    (mapPullbackAdj h) (mapPullbackAdj (f ≫ g)) (mapPullbackAdj (g ≫ h))
    (mapPullbackAdj (f ≫ g ≫ h)) (Over.mapComp f g).inv (Over.mapComp g h).inv
    (Over.mapComp f (g ≫ h)).inv
    ((Over.mapComp (f ≫ g) h).inv ≫ (Over.mapCongr _ _ (Category.assoc f g h)).hom)
    (mapComp_assoc f g h)
  rw [rightAdjointCompNatTrans, ← conjugateEquiv_comp (mapPullbackAdj (f ≫ g ≫ h))
      (mapPullbackAdj ((f ≫ g) ≫ h))
      ((mapPullbackAdj (f ≫ g)).comp (mapPullbackAdj h))] at key
  simpa only [pullbackComp_hom, pullbackCongr', conjugateIsoEquiv_apply_hom,
    rightAdjointCompNatTrans, Category.assoc] using key

/-- Base change along an isomorphism is an equivalence of slice categories. -/
instance isEquivalence_pullback_of_isIso {X Y : T} (f : X ⟶ Y) [IsIso f]
    [HasPullbacksAlong f] : (pullback f).IsEquivalence :=
  (mapPullbackAdj f).isEquivalence_right_of_isEquivalence_left

end CategoryTheory.Over

end
