/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/OpenImmersionFlatChartDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.CandidateEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.DescentDatumSaturation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.PointSetCoverLocallySurjective

/-!
# Effective descent of open immersions along flat morphisms

A descent datum of open immersions along a morphism `q : c ⟶ a` of the big fppf site,
surjective, flat and locally of finite presentation, is an open subscheme of `c` that is the
preimage of an open subscheme of `a`, which represents the descended sheaf.

## Main results

* `AlgebraicGeometry.Space.isLocallyInjective_pullback_snd_of_flat`
* `AlgebraicGeometry.Space.presheaf_pullback_snd_isOpenImmersion_of_flatChart`

## References

* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a c : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a}
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A ⟶ X} {r : A ⟶ yoneda.obj c}

/-- Let `r : A ⟶ h_c` be the base change of `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`, for a morphism
`q : c ⟶ a` that is surjective, flat and locally of finite presentation.  If `r` is a monomorphism,
then `X ×[Y] h_a ⟶ h_a` is locally injective. -/
theorem isLocallyInjective_pullback_snd_of_flat (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hrmono : Mono r) (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q)) :
    Presheaf.IsLocallyInjective (BigFppfOver.topology B S hS) (pullback.snd f h) := by
  refine Presheaf.isLocallyInjective_of_forall_yoneda _ _ fun T x y hxy ↦ ?_
  obtain ⟨s, hs⟩ := yoneda.map_surjective (x ≫ pullback.snd f h)
  have hκ1 := (IsPullback.of_hasPullback f h).lift_fst m (r ≫ yoneda.map q)
    (by rw [sq.w, Category.assoc])
  have hκ2 := (IsPullback.of_hasPullback f h).lift_snd m (r ≫ yoneda.map q)
    (by rw [sq.w, Category.assoc])
  obtain ⟨α, hα, hα'⟩ := exists_lift_comp_eq sq hκ1 hκ2 x hs.symm
  obtain ⟨β, hβ, hβ'⟩ := exists_lift_comp_eq sq hκ1 hκ2 y (hxy.symm.trans hs.symm)
  refine ⟨_, _, generate_singleton_pullback_fst_mem_bigFppf_topology hqs hqf hqp s, ?_⟩
  rw [← hα, ← hβ, (cancel_mono r).1 (hα'.trans hβ'.symm)]

/-- Let `r : A ⟶ h_c` be a descent datum of open immersions along a morphism `q : c ⟶ a` that is
surjective, flat and locally of finite presentation.  There is an open subscheme `b` of `a` whose
preimage in `c` is the image of `r`, and a morphism `T ⟶ a` factors through `b` if its image lies in
`b`. -/
private theorem exists_openSubscheme_preimage_eq_range (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q))
    (hr : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsOpenImmersion.{u})
      (BigFppfOver.toScheme B S hS)).presheaf r) :
    ∃ (b : BigFppfOver B S hS) (i : b ⟶ a),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i) ∧
      ((BigFppfOver.toScheme B S hS).map q).base ⁻¹'
          Set.range ((BigFppfOver.toScheme B S hS).map i).base =
        Set.range ((BigFppfOver.toScheme B S hS).map (hr.rep.snd (𝟙 (yoneda.obj c)))).base ∧
      Subfunctor.range (pullback.snd f h) ≤ Subfunctor.range (yoneda.map i) := by
  have hoi : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (hr.rep.snd (𝟙 (yoneda.obj c)))) := hr.property_snd _
  have hopen := UniversallyOpen.of_flat ((BigFppfOver.toScheme B S hS).map q)
  obtain ⟨b, i, hi, hrange, huniv⟩ := exists_restrict_bigFppfOver a
    ⟨_, ((BigFppfOver.toScheme B S hS).map q).isOpenMap _ (Scheme.Hom.isOpenEmbedding
      ((BigFppfOver.toScheme B S hS).map (hr.rep.snd (𝟙 (yoneda.obj c))))).isOpen_range⟩
  refine ⟨b, i, hi, ?_, ?_⟩
  · rw [← preimage_image_range_eq_range sq hr.rep hqs]
    exact congrArg _ hrange
  · rintro T s ⟨x, rfl⟩
    obtain ⟨g, hg⟩ := huniv ((pullback.snd f h).app T x)
      (range_subset_image_range sq hr.rep hqs (yonedaEquiv.symm x)
        (yonedaEquiv_symm_comp_pullback_snd x))
    exact ⟨g, hg⟩

/-- Let `r : A ⟶ h_c` be a descent datum along `q : c ⟶ a`, surjective, flat and locally of finite
presentation, and `i : b ⟶ a` a monomorphism such that the preimage of its image in `c` lies in the
image of `r`, an open immersion.  Then a morphism `X ×[Y] h_a ⟶ h_b` over `h_a` is locally
surjective. -/
private theorem isLocallySurjective_of_comp_eq_pullback_snd
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q))
    (hr : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsOpenImmersion.{u})
      (BigFppfOver.toScheme B S hS)).presheaf r) {b : BigFppfOver B S hS} {i : b ⟶ a} [Mono i]
    (hrange : ((BigFppfOver.toScheme B S hS).map q).base ⁻¹'
        Set.range ((BigFppfOver.toScheme B S hS).map i).base ⊆
      Set.range ((BigFppfOver.toScheme B S hS).map (hr.rep.snd (𝟙 (yoneda.obj c)))).base)
    {l : pullback f h ⟶ yoneda.obj b} (hl : l ≫ yoneda.map i = pullback.snd f h) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) l := by
  refine Presheaf.isLocallySurjective_of_forall_yoneda _ _ fun T x ↦ ?_
  obtain ⟨w, rfl⟩ := yoneda.map_surjective x
  obtain ⟨v, hv⟩ := BigFppfOver.exists_factor_of_range_le (hr.rep.snd (𝟙 (yoneda.obj c)))
    (hr.property_snd _) (pullback.snd (w ≫ i) q) <| by
      rintro _ ⟨z, rfl⟩
      refine hrange ⟨((BigFppfOver.toScheme B S hS).map (pullback.fst (w ≫ i) q ≫ w)).base z, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
        ← pullback.condition, Category.assoc]
  have hw := hr.rep.w (𝟙 (yoneda.obj c))
  rw [Category.comp_id] at hw
  refine ⟨_, pullback.fst (w ≫ i) q, yoneda.map v ≫ hr.rep.fst (𝟙 (yoneda.obj c)) ≫
    pullback.lift m (r ≫ yoneda.map q) (by rw [sq.w, Category.assoc]),
    generate_singleton_pullback_fst_mem_bigFppf_topology hqs hqf hqp (w ≫ i), ?_⟩
  rw [← cancel_mono (yoneda.map i), Category.assoc, hl, Category.assoc, Category.assoc,
    pullback.lift_snd, reassoc_of% hw, ← Functor.map_comp, ← Functor.map_comp, reassoc_of% hv,
    ← pullback.condition, ← Functor.map_comp, ← Functor.map_comp, Category.assoc]

/-- Let `r : A ⟶ h_c` be the base change of a morphism of sheaves `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`,
for a morphism `q : c ⟶ a` that is surjective, flat and locally of finite presentation.  If `r` is
an open immersion, then so is `X ×[Y] h_a ⟶ h_a`. -/
theorem presheaf_pullback_snd_isOpenImmersion_of_flatChart
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y)
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q))
    (hr : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsOpenImmersion.{u})
      (BigFppfOver.toScheme B S hS)).presheaf r) :
    (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsOpenImmersion.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h) := by
  obtain ⟨b, i, hi, hrange, hle⟩ := exists_openSubscheme_preimage_eq_range sq hqs hqf hqp hr
  have hRI : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsOpenImmersion.{u})
      (BigFppfOver.toScheme B S hS))).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _).respectsIso
  have hmono : (@_root_.AlgebraicGeometry.IsOpenImmersion.{u}) ≤
      MorphismProperty.monomorphisms Scheme.{u} :=
    fun _ _ g (_ : _root_.AlgebraicGeometry.IsOpenImmersion g) ↦ (inferInstance : Mono g)
  have _ : Mono i := (BigFppfOver.toScheme B S hS).mono_of_mono_map (hmono _ hi)
  obtain ⟨l, hl⟩ := Subfunctor.exists_comp_eq_of_range_le _ _ hle
  have _ := isLocallyInjective_pullback_snd_of_flat sq (mono_of_presheaf hmono hr) hqs hqf hqp
  have _ : Presheaf.IsLocallyInjective (BigFppfOver.topology B S hS) l :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_fac _ hl
  have _ := isLocallySurjective_of_comp_eq_pullback_snd sq hqs hqf hqp hr hrange.le hl
  have _ := Presheaf.isIso_of_isLocallyInjective_of_isLocallySurjective
    (BigFppfOver.isSheaf_pullback_yoneda_obj f h hX hY) (BigFppfOver.isSheaf_yoneda_obj B S hS b) l
  rw [← hl]
  exact MorphismProperty.RespectsIso.precomp _ l _
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ i).2 hi)

end AlgebraicGeometry.Space
