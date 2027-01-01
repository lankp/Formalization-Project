/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentableByAlgebraicSpaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.SpecializingSurjection

/-!
# The source of a morphism representable by algebraic spaces

Let `a : F ⟶ G` be a morphism of presheaves on the big fppf site of a scheme that is representable
by algebraic spaces.  Its relative diagonal is representable, and if `G` is an algebraic space, so
is `F`.

## Main results

* `AlgebraicGeometry.isAlgebraicSpace_of_isRepresentableByAlgebraicSpaces`
* `AlgebraicGeometry.relativelyRepresentable_pullback_diagonal_of_isRepresentableByAlgebraicSpaces`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02YS, 05LA
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `j₁` and `j₂` be the two lifts to `V ×_G F` of the components of `ξ : V ⟶ F ×_G F`.  A point
of `V` lands in the relative diagonal if and only if `j₁` and `j₂` agree on it. -/
private theorem comp_diagonal_eq_comp_iff {C : Type*} [Category* C] [HasPullbacks C]
    {F G V T : C} {a : F ⟶ G} {ξ : V ⟶ pullback a a} {b : V ⟶ G} {j₁ j₂ : V ⟶ pullback b a}
    (h₁ : j₁ ≫ pullback.fst b a = 𝟙 V) (h₂ : j₂ ≫ pullback.fst b a = 𝟙 V)
    (h₁' : j₁ ≫ pullback.snd b a = ξ ≫ pullback.fst a a)
    (h₂' : j₂ ≫ pullback.snd b a = ξ ≫ pullback.snd a a) (s : T ⟶ F) (t : T ⟶ V) :
    s ≫ pullback.diagonal a = t ≫ ξ ↔ s = t ≫ ξ ≫ pullback.fst a a ∧ t ≫ j₁ = t ≫ j₂ := by
  constructor
  · intro h
    have h₃ : s = t ≫ ξ ≫ pullback.fst a a := by simpa using congrArg (· ≫ pullback.fst a a) h
    have h₄ : s = t ≫ ξ ≫ pullback.snd a a := by simpa using congrArg (· ≫ pullback.snd a a) h
    exact ⟨h₃, pullback.hom_ext (by simp [h₁, h₂]) (by simp [h₁', h₂', ← h₃, ← h₄])⟩
  · rintro ⟨rfl, h⟩
    have h' : t ≫ ξ ≫ pullback.fst a a = t ≫ ξ ≫ pullback.snd a a := by
      simpa [h₁', h₂'] using congrArg (· ≫ pullback.snd _ _) h
    exact pullback.hom_ext (by simp) (by simpa using h')

/-- The relative diagonal of a morphism representable by algebraic spaces is representable.  This
strengthens [Stacks, Tag 05LA], which says that it is representable by algebraic spaces. -/
@[stacks 05LA]
theorem relativelyRepresentable_pullback_diagonal_of_isRepresentableByAlgebraicSpaces
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (a : F ⟶ G) (ha : Space.IsRepresentableByAlgebraicSpaces B S hS a) :
    yoneda.relativelyRepresentable (pullback.diagonal a) := by
  rw [yoneda_relativelyRepresentable_iff_pullback_representable]
  intro U ξ₀
  let ξ : yoneda.obj U ⟶ pullback a a := yonedaEquiv.symm ξ₀
  let α := ξ ≫ pullback.fst a a
  let β := ξ ≫ pullback.snd a a
  let j₁ : yoneda.obj U ⟶ pullback (α ≫ a) a := pullback.lift (𝟙 _) α (Category.id_comp _)
  let j₂ : yoneda.obj U ⟶ pullback (α ≫ a) a :=
    pullback.lift (𝟙 _) β (by simp [α, β, pullback.condition])
  obtain ⟨W, w, p, hp⟩ := (ha U (α ≫ a)).diagonal_representable (prod.lift j₁ j₂)
  have key {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (s : T ⟶ F) (t : T ⟶ yoneda.obj U) :
      s ≫ pullback.diagonal a = t ≫ ξ ↔ s = t ≫ α ∧ t ≫ j₁ = t ≫ j₂ :=
    comp_diagonal_eq_comp_iff (pullback.lift_fst ..) (pullback.lift_fst ..)
      (pullback.lift_snd ..) (pullback.lift_snd ..) s t
  have hw {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {q : T ⟶ _} {t : T ⟶ yoneda.obj U}
      (h : q ≫ diag _ = t ≫ prod.lift j₁ j₂) : q = t ≫ j₁ ∧ q = t ≫ j₂ :=
    ⟨by simpa [diag] using congrArg (· ≫ Limits.prod.fst) h,
      by simpa [diag] using congrArg (· ≫ Limits.prod.snd) h⟩
  have hsq : IsPullback (yoneda.map w ≫ α) (yoneda.map w) (pullback.diagonal a) ξ := by
    refine ⟨⟨(key _ _).2 ⟨rfl, (hw hp.w).1.symm.trans (hw hp.w).2⟩⟩,
      ⟨PullbackCone.isLimitAux' _ fun s ↦ ?_⟩⟩
    obtain ⟨h₁, h₂⟩ := (key _ _).1 s.condition
    have h : (s.snd ≫ j₁) ≫ diag _ = s.snd ≫ prod.lift j₁ j₂ :=
      prod.hom_ext (by simp [diag]) (by simp [diag, h₂])
    refine ⟨hp.lift _ _ h, ?_, hp.lift_snd _ _ h, fun {m} _ hm ↦ hp.hom_ext ?_ ?_⟩
    · exact (hp.lift_snd_assoc _ _ h α).trans h₁.symm
    · rw [hp.lift_fst, (hw hp.w).1]
      exact (Category.assoc ..).symm.trans (congrArg (· ≫ j₁) hm)
    · exact hm.trans (hp.lift_snd _ _ h).symm
  exact Functor.IsRepresentable.mk' (X := W)
    (hsq.isoIsPullback F _ (.of_hasPullback (pullback.diagonal a) ξ) ≪≫ pullbackSymmetry _ ξ)

/-- If `w` and `f` have a property of schemes that is stable under composition and base change, then
so has the composite of `w` with the base change of `f` along `a`. -/
theorem presheaf_comp_of_isPullback {Q : MorphismProperty Scheme.{u}}
    (hQ : Q.IsStableUnderComposition) {F G X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U W : BigFppfOver B S hS} {f : yoneda.obj U ⟶ G} {a : F ⟶ G}
    {p : X ⟶ yoneda.obj U} {p' : X ⟶ F} (h : IsPullback p p' f a) {w : yoneda.obj W ⟶ X}
    (hw : (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf w)
    (hf : (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f) :
    (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (w ≫ p') := by
  have := Space.inverseImage_isStableUnderComposition B S hS hQ
  have := MorphismProperty.relative_isStableUnderBaseChange
    (F := yoneda) (Q.inverseImage (BigFppfOver.toScheme B S hS))
  have := MorphismProperty.relative_isStableUnderComposition
    (F := yoneda) (Q.inverseImage (BigFppfOver.toScheme B S hS))
  exact MorphismProperty.comp_mem _ _ _ hw
    (MorphismProperty.IsStableUnderBaseChange.of_isPullback h hf)

/-- **Stacks 02YS.** If a morphism of presheaves is representable by algebraic spaces and its target
is an algebraic space, then so is its source. -/
@[stacks 02YS]
theorem isAlgebraicSpace_of_isRepresentableByAlgebraicSpaces
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (a : F ⟶ G) (ha : Space.IsRepresentableByAlgebraicSpaces B S hS a)
    (hG : IsAlgebraicSpace B S hS G) :
    IsAlgebraicSpace B S hS F := by
  let P : MorphismProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := yoneda.relativelyRepresentable
  have heq (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
      diag X = pullback.diagonal (terminal.from X) ≫ (prodIsoPullback X X).inv := by cat_disch
  have hdiag (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
      P (diag X) ↔ P (pullback.diagonal (terminal.from X)) := by
    rw [heq, MorphismProperty.cancel_right_of_respectsIso (P := P)]
  have hF : P (pullback.diagonal (terminal.from F)) := by
    simpa only [MorphismProperty.diagonal_iff, terminal.comp_from] using
      MorphismProperty.comp_mem P.diagonal a (terminal.from G)
        (relativelyRepresentable_pullback_diagonal_of_isRepresentableByAlgebraicSpaces B S hS a ha)
        ((hdiag G).1 hG.diagonal_representable)
  obtain ⟨U, f, hfSurjective, hfEtale⟩ := hG.exists_atlas
  obtain ⟨W, w, hwSurjective, hwEtale⟩ := (ha U f).exists_atlas
  exact ⟨Space.isSheaf_of_isRepresentableByAlgebraicSpaces B S hS a ha hG.isSheaf, (hdiag F).2 hF,
    W, w ≫ pullback.snd f a,
    presheaf_comp_of_isPullback B S hS surjective_isStableUnderComposition.{u}
      (.of_hasPullback f a) hwSurjective hfSurjective,
    presheaf_comp_of_isPullback B S hS etale_isStableUnderComposition.{u}
      (.of_hasPullback f a) hwEtale hfEtale⟩

end AlgebraicGeometry

end
