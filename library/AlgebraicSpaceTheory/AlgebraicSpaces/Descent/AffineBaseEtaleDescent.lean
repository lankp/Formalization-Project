/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineBaseEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ZariskiCoverSizeBound

/-!
# Descent along étale morphisms: reduction to an affine base

## Main results

* `AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_of_affineBase`: effective descent
  along surjective étale morphisms `c ⟶ a` of the big fppf site of `S` holds if it holds for affine
  `a`.

## References

* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `r : A ⟶ h_c` be the base change of `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`, and `u : V ⟶ a` a
morphism of the site.  Then the base change of `r` along `c ×[a] V ⟶ c` is the base change of `f`
along `h_{c ×[a] V} ⟶ h_V ⟶ h_a ⟶ Y`. -/
theorem isPullback_restrict_of_isPullback {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a c V : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a}
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A ⟶ X} {r : A ⟶ yoneda.obj c}
    (sq : IsPullback m r f (yoneda.map q ≫ h)) (u : V ⟶ a) :
    IsPullback (pullback.fst r (yoneda.map (pullback.fst q u)) ≫ m)
      (pullback.snd r (yoneda.map (pullback.fst q u))) f
      (yoneda.map (pullback.snd q u) ≫ yoneda.map u ≫ h) := by
  have heq : yoneda.map (pullback.fst q u) ≫ yoneda.map q ≫ h =
      yoneda.map (pullback.snd q u) ≫ yoneda.map u ≫ h := by
    rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc, ← Functor.map_comp,
      pullback.condition]
  rw [← heq]
  exact (IsPullback.of_hasPullback _ _).paste_horiz sq

/-- Let `P` be a property that descends along surjective flat morphisms locally of finite
presentation.  Effective descent for `P` along surjective étale morphisms `c ⟶ a` holds if it holds
for affine `a`.  See [Stacks, Tag 02W8]. -/
theorem isEffectiveDescentAlongSurjectiveEtale_of_affineBase
    {P : MorphismProperty Scheme.{u}}
    [P.RespectsIso] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (H : ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
      ∀ ⦃a c : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (q : c ⟶ a),
        IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        Surjective ((BigFppfOver.toScheme B S hS).map q) →
        Etale ((BigFppfOver.toScheme B S hS).map q) →
        ∀ ⦃A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (m : A ⟶ X) (r : A ⟶ yoneda.obj c),
          IsPullback m r f (yoneda.map q ≫ h) →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf r →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h)) :
    IsEffectiveDescentAlongSurjectiveEtale B S hS P := by
  refine isEffectiveDescentAlongSurjectiveEtale_of_zariskiCover_of_mk_lt_cutoff ?_
  intro X Y f hX hY a c h q hqs hqe A m r sq hr
  have _ := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have hstable := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (P.inverseImage (BigFppfOver.toScheme B S hS))
  obtain ⟨W, k, hk, hsurj, -⟩ := exists_affineOpen_cover_isPullback (P := P) (pullback.snd f h)
    fun {V} u hV ↦ by
      have hsq := (IsPullback.of_hasPullback q u).map (BigFppfOver.toScheme B S hS)
      exact exists_isPullback_restrict_of_presheaf f h u <|
        H f hX hY (yoneda.map u ≫ h) (pullback.snd q u) hV
          (MorphismProperty.of_isPullback hsq hqs) (MorphismProperty.of_isPullback hsq hqe) _ _
          (isPullback_restrict_of_isPullback sq u)
          (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hr)
  exact ⟨_, ((BigFppfOver.toScheme B S hS).obj a).mk_affineOpens_le_size.trans_lt
    a.left.property, W, k, hk, hsurj⟩

end AlgebraicGeometry.Space
