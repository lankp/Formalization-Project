/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/RelocalizeReflectsRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRepresentable

/-!
# Extension reflects representable presheaves

Let `f : V ⟶ U` be a morphism of a category `C` and `Λ` the extension of presheaves from `C/V` to
`C/U`.

## Main results

* `CategoryTheory.OverShriek.reflectsIsomorphisms_relocalizePresheafFunctor`: `Λ` reflects
  isomorphisms.
* `CategoryTheory.OverShriek.exists_left_eq_nonempty_iso_yoneda`: if `Λ G` is representable, then
  so is `G`, by an object with the same underlying object of `C`.
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.OverShriek

variable {C : Type u} [Category.{v} C] {U V : C} (f : V ⟶ U)

/-- The extension of presheaves along a morphism of `C` reflects isomorphisms. -/
instance reflectsIsomorphisms_relocalizePresheafFunctor :
    (relocalizePresheafFunctor f).ReflectsIsomorphisms := by
  have : (Over.map (yoneda.map f) ⋙ Over.forget (yoneda.obj U)).ReflectsIsomorphisms := by
    rw [Over.mapForget_eq]
    infer_instance
  have : (Over.map (yoneda.map f)).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_comp _ (Over.forget (yoneda.obj U))
  change (presheafFunctorToOver ⋙ Over.map (yoneda.map f) ⋙
    fiberFunctor (𝟙 (yoneda.obj U))).ReflectsIsomorphisms
  infer_instance

/-- If `Λ G` is represented by an object `T` of `C/U`, then `G` is represented by an object `T'` of
`C/V` with `T'.left = T.left`. -/
theorem exists_left_eq_nonempty_iso_yoneda {G : (Over V)ᵒᵖ ⥤ Type v} {T : Over U}
    (e : (relocalizePresheafFunctor f).obj G ≅ yoneda.obj T) :
    ∃ T' : Over V, T'.left = T.left ∧ Nonempty (G ≅ yoneda.obj T') := by
  obtain ⟨ψ, h, σ, hσ⟩ := exists_eq_relocalizeYonedaFactorIso_comp f e.inv
  have hΛ : (relocalizePresheafFunctor f).map σ =
      (relocalizeYonedaFactorIso f h).inv ≫ e.inv := by
    rw [hσ, Iso.inv_hom_id_assoc]
  have : IsIso ((relocalizePresheafFunctor f).map σ) := by
    rw [hΛ]
    infer_instance
  have : IsIso σ := isIso_of_reflects_iso σ (relocalizePresheafFunctor f)
  exact ⟨Over.mk ψ, rfl, ⟨(asIso σ).symm⟩⟩

end CategoryTheory.OverShriek
