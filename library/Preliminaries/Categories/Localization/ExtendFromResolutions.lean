/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Localization/ExtendFromResolutions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Extending an isomorphism of localized functors from a class of resolutions

Let `Q : C ⥤ D` be a localization and `R : C ⥤ C` a functorial resolution: a functor with
`η : 𝟭 C ⟶ R` whose components become invertible in `D` and whose values have a property `P`. An
isomorphism between functors `F, G : D ⥤ E` at the images of the objects with property `P`, natural
for all morphisms between them, extends to an isomorphism `F ≅ G`. Examples are the K-injective
resolutions of complexes.
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]

/-- An isomorphism between two functors on a localized category at the images of the objects with
property `P`, natural for all morphisms between them, extends to an isomorphism of functors. -/
theorem exists_natIso_of_isoOnResolutions
    (Q : C ⥤ D) (W : MorphismProperty C) [Q.IsLocalization W]
    (R : C ⥤ C) (η : 𝟭 C ⟶ R) [∀ c, IsIso (Q.map (η.app c))]
    (P : C → Prop) (hR : ∀ c, P (R.obj c))
    (F G : D ⥤ E) (e : ∀ c, P c → (F.obj (Q.obj c) ≅ G.obj (Q.obj c)))
    (he : ∀ {c c'} (hc : P c) (hc' : P c') (f : c ⟶ c'),
      F.map (Q.map f) ≫ (e c' hc').hom = (e c hc).hom ≫ G.map (Q.map f)) :
    ∃ e' : F ≅ G, ∀ c (hc : P c), e'.hom.app (Q.obj c) = (e c hc).hom := by
  let t : Q ⋙ F ≅ Q ⋙ G := NatIso.ofComponents
    (fun c ↦ F.mapIso (asIso (Q.map (η.app c))) ≪≫ e (R.obj c) (hR c) ≪≫
      (G.mapIso (asIso (Q.map (η.app c)))).symm)
    (by
      intro c c' f
      dsimp
      have hn := congrArg (fun k ↦ Q.map k) (η.naturality f)
      dsimp at hn
      simp only [Functor.map_comp] at hn
      have hF := congrArg (fun k ↦ F.map k) hn
      have hG := congrArg (fun k ↦ G.map k) hn
      simp only [Functor.map_comp] at hF hG
      simp only [Category.assoc]
      rw [reassoc_of% hF, reassoc_of% (he (hR c) (hR c') (R.map f))]
      congr 2
      apply (cancel_mono (G.map (Q.map (η.app c')))).mp
      simp only [Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id, Category.comp_id]
      rw [Q.map_comp, hn]
      simp)
  let ff := Localization.fullyFaithfulWhiskeringLeft Q W E
  refine ⟨ff.preimageIso t, ?_⟩
  intro c hc
  have ht := congrArg (fun k ↦ k.app c) (ff.map_preimage t.hom)
  change (ff.preimageIso t).hom.app (Q.obj c) = _ at ht
  rw [ht]
  dsimp [t]
  rw [reassoc_of% (he hc (hR c) (η.app c))]
  simp

end CategoryTheory

end
