/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Representable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.DiagonalRepresentable

/-!
# Representable morphisms of presheaves on a big fppf site

A morphism `a : F ⟶ G` of presheaves of sets on the big fppf site of a scheme `S` is
*representable* if every base change of `a` by a representable presheaf is representable, that is,
`yoneda.relativelyRepresentable a`.  If `G` is a sheaf or an algebraic space, then so is `F`.

## Main results

* `AlgebraicGeometry.isSheaf_of_forall_isSheaf_pullback`: if `G` is a sheaf and every base change
  of `a : F ⟶ G` by a representable presheaf is a sheaf, then `F` is a sheaf.
* `AlgebraicGeometry.isSheaf_of_relativelyRepresentable`: the source of a representable morphism to
  a sheaf is a sheaf.
* `AlgebraicGeometry.isAlgebraicSpace_of_relativelyRepresentable`: the source of a representable
  morphism to an algebraic space is an algebraic space.

## References

* [Stacks Project, Tag 02W9](https://stacks.math.columbia.edu/tag/02W9)
* [Stacks Project, Tag 02WA](https://stacks.math.columbia.edu/tag/02WA)
* [Stacks Project, Tag 02WB](https://stacks.math.columbia.edu/tag/02WB)
* [Stacks Project, Tag 02WY](https://stacks.math.columbia.edu/tag/02WY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

add_to_stacks 02W9
  "for the Yoneda embedding of a category with fibre products, `h_f` is representable"
  CategoryTheory.Functor.relativelyRepresentable.map

add_to_stacks 02WA "representable transformations are stable under composition"
  CategoryTheory.Functor.relativelyRepresentable.isMultiplicative

add_to_stacks 02WB "representable transformations are stable under base change"
  CategoryTheory.Functor.relativelyRepresentable.isStableUnderBaseChange

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `a : F ⟶ G` be a morphism to a sheaf on the big fppf site of `S`.  If the base change of
`a` along every morphism from a representable presheaf is a sheaf, then `F` is a sheaf. -/
theorem isSheaf_of_forall_isSheaf_pullback (a : F ⟶ G)
    (hpb : ∀ (X : BigFppfOver B S hS) (v : yoneda.obj X ⟶ G),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) (pullback v a))
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G) :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) F := by
  rw [isSheaf_iff_isSheaf_of_type] at hG ⊢
  intro X R hR
  rw [Presieve.isSheafFor_iff_yonedaSheafCondition]
  intro f
  obtain ⟨g, hg, hg'⟩ := Presieve.isSheafFor_iff_yonedaSheafCondition.1 (hG R hR) (f ≫ a)
  obtain ⟨l, hl, hl'⟩ := Presieve.isSheafFor_iff_yonedaSheafCondition.1
    ((isSheaf_iff_isSheaf_of_type _ _).1 (hpb X g) R hR) (pullback.lift R.functorInclusion f hg)
  refine ⟨l ≫ pullback.snd g a, by simpa using hl =≫ pullback.snd g a, fun t ht ↦ ?_⟩
  have hta : t ≫ a = g := hg' _ (by rw [← ht, Category.assoc])
  have := hl' (pullback.lift (𝟙 _) t (by rw [Category.id_comp, hta]))
    (pullback.hom_ext (by simp) (by simp [ht]))
  rw [← this, pullback.lift_snd]

/-- A presheaf on the big fppf site of `S` with a representable morphism to a sheaf is a sheaf. -/
theorem isSheaf_of_relativelyRepresentable (a : F ⟶ G) (ha : yoneda.relativelyRepresentable a)
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G) :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) F :=
  isSheaf_of_forall_isSheaf_pullback B S hS a (fun _ v ↦
    have h := (ha.isPullback v).flip
    (Presheaf.isSheaf_of_iso_iff h.isoPullback).1 (BigFppfOver.isSheaf_yoneda_obj B S hS _)) hG

/-- A presheaf on the big fppf site of `S` with a representable morphism to an algebraic space is an
algebraic space. -/
@[stacks 02WY]
theorem isAlgebraicSpace_of_relativelyRepresentable (a : G ⟶ F)
    (ha : yoneda.relativelyRepresentable a) (hF : IsAlgebraicSpace B S hS F) :
    IsAlgebraicSpace B S hS G := by
  have hdiag : yoneda.relativelyRepresentable (diag G) := by
    refine (MorphismProperty.diag_iff_diagonal_terminal _ _).2 ?_
    rw [← terminal.comp_from a]
    exact MorphismProperty.comp_mem
      (yoneda (C := BigFppfOver B S hS)).relativelyRepresentable.diagonal
      _ _ ha.diagonal
        ((MorphismProperty.diag_iff_diagonal_terminal _ _).1 hF.diagonal_representable)
  obtain ⟨U, f, hfs, hfe⟩ := hF.exists_atlas
  obtain ⟨U', _, t', hpb⟩ := ha f
  exact ⟨isSheaf_of_relativelyRepresentable B S hS a ha hF.isSheaf, hdiag, U', t',
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hpb.flip hfs,
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hpb.flip hfe⟩

end AlgebraicGeometry
