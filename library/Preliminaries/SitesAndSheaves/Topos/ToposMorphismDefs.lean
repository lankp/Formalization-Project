/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/ToposMorphismDefs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Cocontinuous functors and dense subsites

Let `u : C ⥤ D` be a cocontinuous functor of sites that preserves coverings and is, locally on
`C`, full and faithful.

## Main results

* `CategoryTheory.Functor.mem_of_functorPushforward_mem`: a sieve on `X` covers if its image
  covers `u(X)`.
* `CategoryTheory.Functor.isDenseSubsite_of_isCocontinuous`: if the values of `u` cover each
  object of `D`, then `C` is a dense subsite of `D`.

## References

* [Stacks Project, Tag 03A0](https://stacks.math.columbia.edu/tag/03A0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

section DenseSubsite

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (u : C ⥤ D)
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- Let `u : C ⥤ D` be a cocontinuous functor of sites that is, locally on `C`, full and faithful.
If the image of a sieve `S` on `X` covers `u(X)`, then `S` covers `X`. -/
theorem mem_of_functorPushforward_mem [u.IsCocontinuous J K]
    (hfaithful : ∀ ⦃U' U : C⦄ (a b : U' ⟶ U), u.map a = u.map b → Sieve.equalizer a b ∈ J U')
    (hfull : ∀ ⦃U' U : C⦄ (c : u.obj U' ⟶ u.obj U), u.imageSieve c ∈ J U')
    {X : C} {S : Sieve X} (hS : S.functorPushforward u ∈ K (u.obj X)) :
    S ∈ J X := by
  refine J.transitive (u.cover_lift J K hS) S ?_
  rintro Y h ⟨Z, g, ψ, hg, hcomp⟩
  refine J.transitive (hfull ψ) _ ?_
  rintro W f ⟨l, hl⟩
  have e : u.map (l ≫ g) = u.map (f ≫ h) := by simp [hl, hcomp]
  refine J.superset_covering ?_ (hfaithful (l ≫ g) (f ≫ h) e)
  intro V e' he'
  rw [Sieve.pullback_apply, Sieve.pullback_apply]
  have key : (e' ≫ f) ≫ h = (e' ≫ l) ≫ g := by
    simp only [Category.assoc]
    rw [← he']
  rw [key]
  exact S.downward_closed hg _

/-- Let `u : C ⥤ D` be a cocontinuous functor of sites that preserves coverings and is, locally on
`C`, full and faithful, and let each object of `D` have a covering by values of `u`. Then `C` is a
dense subsite of `D`. -/
theorem isDenseSubsite_of_isCocontinuous [u.IsCocontinuous J K] [u.IsCoverDense K]
    (hcover : CoverPreserving J K u)
    (hfaithful : ∀ ⦃U' U : C⦄ (a b : U' ⟶ U), u.map a = u.map b → Sieve.equalizer a b ∈ J U')
    (hfull : ∀ ⦃U' U : C⦄ (c : u.obj U' ⟶ u.obj U), u.imageSieve c ∈ J U') :
    u.IsDenseSubsite J K where
  isCoverDense' := inferInstance
  isLocallyFull' := ⟨fun c ↦ hcover.cover_preserve (hfull c)⟩
  isLocallyFaithful' := ⟨fun a b he ↦ hcover.cover_preserve (hfaithful a b he)⟩
  functorPushforward_mem_iff := fun {_ _} ↦
    ⟨mem_of_functorPushforward_mem u J K hfaithful hfull, hcover.cover_preserve⟩

end DenseSubsite

end CategoryTheory.Functor
