/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ImmersionEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEffectiveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.DescentDatumSaturation

/-!
# Immersions of algebraic spaces and effective descent

Immersions of schemes descend effectively along the surjective étale morphisms of the big fppf site
of `S`.

## Main results

* `AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_isImmersion`: effective descent.
* `AlgebraicGeometry.Space.isImmersion_tfae_of_isAlgebraicSpace`: five equivalent conditions for a
  morphism of algebraic spaces to be an immersion.

## References

* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
* [Stacks Project, Tag 03M4](https://stacks.math.columbia.edu/tag/03M4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `q : C ⟶ A` be a morphism and `V ⊆ A` a subset with `q⁻¹ V` the image of an immersion `w : Z
⟶ C`. If `w` factors through an open subscheme of `C` that `q` maps into the coborder of `V`, then
`Z` is closed in the open subscheme. -/
private theorem isClosedImmersion_of_comp_eq {Z C₁ C A : Scheme.{u}} (q : C ⟶ A) (j : C₁ ⟶ C)
    [_root_.AlgebraicGeometry.IsOpenImmersion j] {w : Z ⟶ C}
    (hw : _root_.AlgebraicGeometry.IsImmersion w) {w₁ : Z ⟶ C₁} (h : w₁ ≫ j = w) {V : Set A}
    (hV : q.base ⁻¹' V = Set.range w.base) (hj : ∀ x, q.base (j.base x) ∈ coborder V) :
    _root_.AlgebraicGeometry.IsClosedImmersion w₁ := by
  subst h
  have : _root_.AlgebraicGeometry.IsImmersion w₁ := .of_comp w₁ j
  refine .of_isPreimmersion _ ?_
  have hr : Set.range w₁.base = j.base ⁻¹' (q.base ⁻¹' closure V) := by
    refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨y, rfl⟩
      have hy : (w₁ ≫ j).base y ∈ q.base ⁻¹' V := hV ▸ ⟨y, rfl⟩
      rw [Scheme.Hom.comp_apply] at hy
      exact subset_closure hy
    · have hxV : q.base (j.base x) ∈ closure V ∩ coborder V := ⟨hx, hj x⟩
      rw [closure_inter_coborder] at hxV
      obtain ⟨y, hy⟩ := hV.le hxV
      exact ⟨y, j.isOpenEmbedding.injective ((Scheme.Hom.comp_apply _ _ _).symm.trans hy)⟩
  rw [hr]
  exact (isClosed_closure.preimage q.continuous).preimage j.continuous

/-- If the outer rectangle over a monomorphism `i` is cartesian, then so is the square before `i`.
-/
private theorem isPullback_of_comp_mono_left {C : Type*} [Category* C] {P X Y Z W : C} {fst : P ⟶ X}
    {l : P ⟶ W} {i : W ⟶ Z} {f : X ⟶ Y} {h : Z ⟶ Y} [Mono i] (sq : IsPullback fst (l ≫ i) f h) :
    IsPullback fst l f (i ≫ h) :=
  ⟨⟨by rw [sq.w, Category.assoc]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ sq.lift s.fst (s.snd ≫ i) (by rw [s.condition, Category.assoc]))
    (fun s ↦ sq.lift_fst _ _ _)
    (fun s ↦ (cancel_mono i).1 (by rw [Category.assoc, sq.lift_snd]))
    (fun s g h₁ h₂ ↦ sq.hom_ext (by rw [h₁, sq.lift_fst])
      (by rw [← Category.assoc, h₂, sq.lift_snd]))⟩⟩

/-- Let `A` be the base change of `f` along `yoneda.map q ≫ h`, represented by an object `v` over
`c`, and let `i : b ⟶ a` be a morphism. If `v ⟶ c` factors through a monomorphism `b ×_a c ⟶ c`,
then `v` also represents the base change of `f` along `b ×_a c ⟶ b ⟶ a`. -/
private theorem isPullback_restrict {X Y A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a b c : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a} {m : A ⟶ X}
    {r : A ⟶ yoneda.obj c} (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hrep : yoneda.relativelyRepresentable r) (i : b ⟶ a) [Mono (pullback.snd i q)]
    {w : hrep.pullback (𝟙 (yoneda.obj c)) ⟶ Limits.pullback i q}
    (hw : w ≫ pullback.snd i q = hrep.snd (𝟙 (yoneda.obj c))) :
    IsPullback (hrep.fst (𝟙 (yoneda.obj c)) ≫ m) (yoneda.map w) f
      (yoneda.map (pullback.fst i q) ≫ yoneda.map i ≫ h) := by
  have H := (hrep.isPullback (𝟙 (yoneda.obj c))).paste_horiz sq
  rw [Category.id_comp, ← hw, Functor.map_comp] at H
  have H' := isPullback_of_comp_mono_left H
  rwa [← Functor.map_comp_assoc, ← pullback.condition, Functor.map_comp_assoc] at H'

/-- If `pullback.snd f h` factors through an open immersion `i : b ⟶ a` and the base change of `f`
along `yoneda.map i ≫ h` is a closed immersion, then `pullback.snd f h` is an immersion. -/
private theorem isImmersion_pullback_snd_of_comp_eq {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : X ⟶ Y} {a b : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} (i : b ⟶ a) [Mono i]
    (hi : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i))
    {l : Limits.pullback f h ⟶ yoneda.obj b} (hl : l ≫ yoneda.map i = pullback.snd f h)
    (hc : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsClosedImmersion.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f (yoneda.map i ≫ h))) :
    (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsImmersion.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h) := by
  have : MorphismProperty.RespectsIso (@_root_.AlgebraicGeometry.IsImmersion.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsImmersion.{u}) (BigFppfOver.toScheme B S hS))).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _).respectsIso
  have : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsImmersion.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderComposition :=
    ⟨fun g₁ g₂ (_ : _root_.AlgebraicGeometry.IsImmersion _)
      (_ : _root_.AlgebraicGeometry.IsImmersion _) ↦
        show _root_.AlgebraicGeometry.IsImmersion ((BigFppfOver.toScheme B S hS).map (g₁ ≫ g₂)) by
          rw [Functor.map_comp]
          infer_instance⟩
  have sq : IsPullback (pullback.fst f h) l f (yoneda.map i ≫ h) :=
    isPullback_of_comp_mono_left (hl ▸ IsPullback.of_hasPullback f h)
  rw [← hl, ← sq.isoPullback_hom_snd, Category.assoc]
  refine MorphismProperty.RespectsIso.precomp _ _ _ (MorphismProperty.comp_mem _ _ _ ?_
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ i).2
      (inferInstance : _root_.AlgebraicGeometry.IsImmersion _)))
  exact MorphismProperty.relative_monotone (MorphismProperty.monotone_inverseImage _
    fun _ _ g (_ : _root_.AlgebraicGeometry.IsClosedImmersion g) ↦
      (inferInstance : _root_.AlgebraicGeometry.IsImmersion g)) _ hc

/-- Let the base change of `f` along `yoneda.map q ≫ h` be an immersion whose image in `c` is the
inverse image of `V ⊆ a`, and let `i : b ⟶ a` be the open subscheme on the coborder of `V`. Then the
base change of `f` along `yoneda.map i ≫ h` is a closed immersion. -/
private theorem isClosedImmersion_pullback_snd_of_coborder {X Y A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : X ⟶ Y} (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y) {a b c : BigFppfOver B S hS}
    {h : yoneda.obj a ⟶ Y} {q : c ⟶ a} (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q)) {m : A ⟶ X} {r : A ⟶ yoneda.obj c}
    (sq : IsPullback m r f (yoneda.map q ≫ h)) (hrep : yoneda.relativelyRepresentable r)
    (hr : _root_.AlgebraicGeometry.IsImmersion
      ((BigFppfOver.toScheme B S hS).map (hrep.snd (𝟙 (yoneda.obj c)))))
    {V : Set ((BigFppfOver.toScheme B S hS).obj a)}
    (hV : ((BigFppfOver.toScheme B S hS).map q).base ⁻¹' V =
      Set.range ((BigFppfOver.toScheme B S hS).map (hrep.snd (𝟙 (yoneda.obj c)))).base)
    (i : b ⟶ a)
    (hi : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i))
    (hrange : Set.range ((BigFppfOver.toScheme B S hS).map i).base = coborder V) :
    (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsClosedImmersion.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f (yoneda.map i ≫ h)) := by
  have : Mono i := (BigFppfOver.toScheme B S hS).mono_of_mono_map inferInstance
  have pmap := (IsPullback.of_hasPullback i q).map (BigFppfOver.toScheme B S hS)
  have hj : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (pullback.snd i q)) :=
    MorphismProperty.of_isPullback pmap hi
  have hjV : Set.range ((BigFppfOver.toScheme B S hS).map (pullback.snd i q)).base =
      ((BigFppfOver.toScheme B S hS).map q).base ⁻¹' coborder V := by
    rw [range_snd_of_isPullback pmap, hrange]
  obtain ⟨w, hw⟩ := BigFppfOver.exists_factor_of_range_le (pullback.snd i q) hj
    (hrep.snd (𝟙 (yoneda.obj c))) (by
      rw [hjV, ← hV]
      exact Set.preimage_mono subset_coborder)
  have hwc := isClosedImmersion_of_comp_eq _ _ hr (by rw [← Functor.map_comp, hw]) hV
    fun x ↦ hjV.le ⟨x, rfl⟩
  exact isEffectiveDescentAlongSurjectiveEtale_isClosedImmersion B S hS f hX hY
    (yoneda.map i ≫ h) (pullback.fst i q) (MorphismProperty.of_isPullback pmap.flip hqs)
    (MorphismProperty.of_isPullback pmap.flip hqe) _ _ (isPullback_restrict sq hrep i hw)
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ w).2 hwc)

/-- Immersions of schemes descend effectively along the surjective étale morphisms of the big fppf
site of `S`: the condition of [Stacks, Tag 03I2] holds for them. -/
theorem isEffectiveDescentAlongSurjectiveEtale_isImmersion
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsImmersion.{u}) := by
  intro X Y f hX hY a c h q hqs hqe A m r sq hr
  obtain ⟨V, hVlc, hV⟩ := exists_isLocallyClosed_preimage_eq_range_of_isImmersion sq hqs hqe hr
  obtain ⟨b, i, hi, hrange, huniv⟩ := exists_restrict_bigFppfOver a
    ⟨coborder V, hVlc.isOpen_coborder⟩
  have : Mono i := (BigFppfOver.toScheme B S hS).mono_of_mono_map inferInstance
  obtain ⟨l, hl⟩ := exists_comp_yoneda_map_eq i (pullback.snd f h) fun T x ↦ huniv _
    ((range_subset_image_range sq hr.rep hqs (yonedaEquiv.symm x)
      (yonedaEquiv_symm_comp_pullback_snd x)).trans (by
        rw [← hV]
        exact (Set.image_preimage_subset _ _).trans subset_coborder))
  exact isImmersion_pullback_snd_of_comp_eq i hi hl
    (isClosedImmersion_pullback_snd_of_coborder hX hY hqs hqe sq hr.rep
      (hr.property_snd (𝟙 (yoneda.obj c))) hV i hi hrange)

/-- **Stacks 03M4, immersions.** For a morphism of algebraic spaces over `S` the following are
equivalent: it is an immersion; every base change of it to an object of the site is one; every base
change of it to an affine object of the site is one; its base change along some surjective étale
chart of the target is one; its base changes to the members of some Zariski covering of the target
are immersions. See also [EGA, I 4.2.4]. -/
@[stacks 03M4 "immersions"]
theorem isImmersion_tfae_of_isAlgebraicSpace
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) :
    List.TFAE [
      IsImmersion B S hS f,
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
        IsImmersion B S hS (pullback.snd f g)),
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
        IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
          IsImmersion B S hS (pullback.snd f g)),
      (∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ G),
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        IsImmersion B S hS (pullback.snd f g)),
      (∃ (I : Type u) (U : I → Subfunctor G),
        IsZariskiCover B S hS I U ∧
        ∀ i, IsImmersion B S hS (pullback.snd f (U i).ι))
    ] :=
  isImmersion_tfae B S hS
    (isEffectiveDescentAlongSurjectiveEtale_isImmersion B S hS) hF hG f

end AlgebraicGeometry.Space

end
