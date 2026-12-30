/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.Tactic.TFAE
import Preliminaries.Tags.StacksAttribute

/-! # Pullbacks

This file formalizes the Stacks project section 001U and section 0021.

-/

@[expose] public section

section

add_to_stacks 001V CategoryTheory.IsPullback
add_to_stacks 001V "Uniqueness" CategoryTheory.IsPullback.isoIsPullback

add_to_stacks 08N0 CategoryTheory.IsPullback

add_to_stacks 001X "When the functor is the identity, we recover 001X"
  CategoryTheory.Functor.relativelyRepresentable

add_to_stacks 001X CategoryTheory.Limits.HasPullbacksAlong

add_to_stacks 001Z "Representable morphisms are stable under base change"
  CategoryTheory.Functor.relativelyRepresentable.isStableUnderBaseChange

add_to_stacks 001Y
  "the id functor is multiplicative, hence representable morphisms are stable under composition"
  CategoryTheory.Functor.relativelyRepresentable.isMultiplicative

end

section

add_to_stacks 0022 "existence" CategoryTheory.Limits.functorCategoryHasLimit
add_to_stacks 0022 "pointwise formula" CategoryTheory.Limits.limitObjIsoLimitCompEvaluation

add_to_stacks 0023
  "The definition is same as saying the presheaf morphism `a : F ⟶ G` is representable relative to
  the yoneda functor"
  CategoryTheory.Functor.relativelyRepresentable

add_to_stacks 0024
  CategoryTheory.Functor.relativelyRepresentable.diag_iff

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

variable {𝒞 : Type u} [Category.{v} 𝒞]

/-- **Stacks 0023** (Equivalent definitions of representable presheaf morphisms).
A morphism of presheaves `a : F ⟶ G` on `𝒞` is relatively representable along the Yoneda embedding
if and only if for every object `U : 𝒞` and every section `ξ ∈ G(U)` the pullback presheaf
`h_U ×_G F` is representable. -/
@[stacks 0023 "Equivalent definitions of representable presheaf morphisms"]
lemma CategoryTheory.yoneda_relativelyRepresentable_iff_pullback_representable
  {F G : 𝒞ᵒᵖ ⥤ Type v} (a : F ⟶ G) :
  yoneda.relativelyRepresentable a ↔
  ∀ (U : 𝒞) (ξ : G.obj (op U)), (pullback (yonedaEquiv.symm ξ) a).IsRepresentable := by
  constructor
  · intro ha U ξ
    obtain ⟨V, snd, fst, hpb⟩ := ha (yonedaEquiv.symm ξ)
    refine Functor.IsRepresentable.mk' (X := V) ?_
    simpa using (hpb.isoIsPullback _ _ (IsPullback.of_hasPullback a _) ≪≫
      pullbackSymmetry a (yonedaEquiv.symm ξ))
  · intro h A g
    have : (pullback g a).IsRepresentable := by
      simpa using h A (yonedaEquiv g)
    let i := Functor.reprW (pullback g a) ≪≫ pullbackSymmetry g a
    exact ⟨_, yoneda.preimage <| i.hom ≫ pullback.snd a g, i.hom ≫ pullback.fst a g, by
      simpa using .of_iso_pullback (.mk <| congr(i.hom ≫ $pullback.condition)) i rfl rfl⟩

/-- **Stacks 03KC**.
If `a : F ⟶ G` is a representable morphism of presheaves on `𝒞` and the target `G` is itself
representable, then so is `F`. -/
@[stacks 03KC,
  sga "3 XIV 2.15" "more general"]
lemma CategoryTheory.Functor.isRepresentable_of_relativelyRepresentable_of_target_isRepresentable
    {F G : 𝒞ᵒᵖ ⥤ Type v} (a : F ⟶ G) (ha : yoneda.relativelyRepresentable a)
    [hG : G.IsRepresentable] : F.IsRepresentable := by
  obtain ⟨A, snd, fst, hpb⟩ := ha G.reprW.hom
  have := hpb.isIso_fst_of_isIso
  exact isRepresentable_of_natIso (yoneda.obj A) (asIso fst)

end
