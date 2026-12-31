/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/RepresentableByAlgebraicSpaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic

/-!
# Morphisms representable by algebraic spaces

A morphism of presheaves on the big fppf site of a scheme is *representable by algebraic spaces* if
its base change along every morphism from a scheme is an algebraic space.

## Main definitions

* `AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces`

## Main results

* `AlgebraicGeometry.Space.isAlgebraicSpace_of_iso`: a presheaf isomorphic to an algebraic space is
  one.
* `AlgebraicGeometry.Space.isSheaf_of_isRepresentableByAlgebraicSpaces`: the source of a morphism
  representable by algebraic spaces is a sheaf if its target is one.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02YQ, 02YR, 0AQ3
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-- A presheaf isomorphic to an algebraic space is an algebraic space. -/
lemma isAlgebraicSpace_of_iso (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G)
    (hF : IsAlgebraicSpace B S hS F) : IsAlgebraicSpace B S hS G := by
  refine ⟨(Presheaf.isSheaf_of_iso_iff e).mp hF.isSheaf, ?_, ?_⟩
  · have hnat : diag F ≫ prod.map e.hom e.hom = e.hom ≫ diag G := by
      apply prod.hom_ext <;> simp
    rw [← MorphismProperty.cancel_left_of_respectsIso
      (P := yoneda.relativelyRepresentable) e.hom (diag G), ← hnat]
    exact MorphismProperty.RespectsIso.postcomp _ (prod.map e.hom e.hom) (diag F)
      hF.diagonal_representable
  · obtain ⟨U, f, hfSurjective, hfEtale⟩ := hF.exists_atlas
    exact ⟨U, f ≫ e.hom, MorphismProperty.RespectsIso.postcomp _ e.hom f hfSurjective,
      MorphismProperty.RespectsIso.postcomp _ e.hom f hfEtale⟩

/-- **Stacks 02YQ.** A morphism of presheaves is representable by algebraic spaces if its base
change along every morphism from a scheme is an algebraic space. -/
@[stacks 02YQ, stacks 0AQ3 "the defining condition of an adic morphism"]
abbrev IsRepresentableByAlgebraicSpaces (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : F ⟶ G) : Prop :=
  ∀ (U : BigFppfOver B S hS) (ξ : yoneda.obj U ⟶ G),
    IsAlgebraicSpace B S hS (pullback ξ a)

/-- **Stacks 02YR.** If the target of a morphism representable by algebraic spaces is a sheaf, then
so is its source. -/
@[stacks 02YR]
theorem isSheaf_of_isRepresentableByAlgebraicSpaces
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (a : F ⟶ G)
    (ha : IsRepresentableByAlgebraicSpaces B S hS a)
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G) :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) F := by
  refine (isSheaf_iff_isSheaf_of_type _ _).2 fun X R hR x hx ↦ ?_
  obtain ⟨σ, hσ, hσ'⟩ := (isSheaf_iff_isSheaf_of_type _ _).1 hG R hR (x.map a) (hx.map a)
  let ξ : yoneda.obj X ⟶ G := yonedaEquiv.symm σ
  have hξ {Y : BigFppfOver B S hS} (f : Y ⟶ X) (hf : R.arrows f) :
      yoneda.map f ≫ ξ = yonedaEquiv.symm (x f hf) ≫ a := by
    rw [yonedaEquiv_symm_naturality_right]
    exact (yonedaEquiv_symm_map f.op σ).symm.trans (congrArg yonedaEquiv.symm (hσ f hf))
  let z : Presieve.FamilyOfElements (pullback ξ a) R.arrows := fun Y f hf ↦
    yonedaEquiv (pullback.lift (yoneda.map f) (yonedaEquiv.symm (x f hf)) (hξ f hf))
  have hz : z.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ h ↦ by
    refine (yonedaEquiv_naturality _ g₁).trans (.trans ?_ (yonedaEquiv_naturality _ g₂).symm)
    refine congrArg yonedaEquiv (pullback.hom_ext ?_ ?_)
    · simp [← Functor.map_comp, h]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact (yonedaEquiv_symm_map g₁.op _).symm.trans
        ((congrArg yonedaEquiv.symm (hx g₁ g₂ h₁ h₂ h)).trans (yonedaEquiv_symm_map g₂.op _))
  obtain ⟨t, ht, ht'⟩ := (isSheaf_iff_isSheaf_of_type _ _).1 (ha X ξ).isSheaf R hR z hz
  refine ⟨(pullback.snd ξ a).app _ t, fun Y f hf ↦ ?_, fun s hs ↦ ?_⟩
  · rw [← NatTrans.naturality_apply, ht f hf, ← yonedaEquiv_comp, pullback.lift_snd,
      Equiv.apply_symm_apply]
  · have has : a.app _ s = σ := hσ' _ fun Y f hf ↦
      (NatTrans.naturality_apply a f.op s).symm.trans (congrArg (a.app _) (hs f hf))
    have h : 𝟙 _ ≫ ξ = yonedaEquiv.symm s ≫ a := by
      rw [Category.id_comp, yonedaEquiv_symm_naturality_right, has]
    have hs' := ht' (yonedaEquiv (pullback.lift (𝟙 _) (yonedaEquiv.symm s) h)) fun Y f hf ↦ by
      refine (yonedaEquiv_naturality _ f).trans (congrArg yonedaEquiv (pullback.hom_ext ?_ ?_))
      · simp
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
        exact (yonedaEquiv_symm_map f.op s).symm.trans (congrArg yonedaEquiv.symm (hs f hf))
    rw [← hs', ← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

end AlgebraicGeometry.Space

end
