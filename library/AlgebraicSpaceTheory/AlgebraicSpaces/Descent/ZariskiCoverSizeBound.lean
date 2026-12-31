/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ZariskiCoverSizeBound.lean,
StacksFrontier/AlgebraicGeometry/Descent/FlatChartDescent.lean,
StacksFrontier/AlgebraicGeometry/Descent/AffineBaseQuasiCompactDescent.lean,
StacksFrontier/AlgebraicGeometry/Descent/AffineBaseCoveringSieveStepOne.lean and
StacksFrontier/AlgebraicGeometry/Descent/AffineBaseCoveringSieveDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.AtlasOpenSubspace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoveringSieveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafAlgebraic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchematicLocusRelative
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.SitesAndSheaves.CoproductUniversality
public import SchemeTheory.LimitsOfSchemes.LimitUniverse.AffineTransitionLimit
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage

/-!
# The glueing step of effective descent

Let `f : X ⟶ Y` be a morphism of sheaves on the big fppf site of `S` and `h : h_a ⟶ Y`.  The
projection `X ×[Y] h_a ⟶ h_a` is representable if `X ×[Y] h_a` has a Zariski covering by
representable open subfunctors, indexed by a set of cardinality below the cutoff of the site, and
the sizes of its members have a common bound below the cutoff.  A surjective flat chart of
`X ×[Y] h_a` gives such a bound.

## Main results

* `AlgebraicGeometry.isRepresentable_of_zariskiCover_of_size_le`: a sheaf with such a covering is
  representable.
* `AlgebraicGeometry.Space.exists_size_bound_of_flatChart`: the bound for a presheaf with a
  surjective flat chart.
* `AlgebraicGeometry.Space.presheaf_pullback_snd_of_zariskiCover_of_mk_lt_cutoff`,
  `AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_of_zariskiCover_of_mk_lt_cutoff`,
  `AlgebraicGeometry.Space.isEffectiveDescentAlongCoveringSieve_of_zariskiCover_of_size_le`:
  effective descent from Zariski coverings of the descended sheaves.
* `AlgebraicGeometry.Space.exists_affineOpen_cover_isPullback`: the covering that the affine opens
  of `a` give.

## References

* [Stacks Project, Tag 01JJ](https://stacks.math.columbia.edu/tag/01JJ)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A sheaf on the big fppf site of `S` is representable if it has a Zariski covering by
representable open subfunctors `h_{X i}`, `i ∈ I`, such that `#I` is below the cutoff and the sizes
of the `X i` have a common bound below the cutoff.  See [Stacks, Tag 01JJ]. -/
theorem isRepresentable_of_zariskiCover_of_size_le
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {I : Type u} (hI : #I < B.cutoff) {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (X : I → BigFppfOver B S hS)
    (hX : ∀ i, ((BigFppfOver.toScheme B S hS).obj (X i)).size ≤ μ)
    (f : ∀ i, yoneda.obj (X i) ⟶ F)
    (hf : ∀ i, Space.IsOpenImmersion B S hS (f i))
    (hsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc f)) :
    F.IsRepresentable :=
  isRepresentable_of_openCharts ⟨F, hF⟩ X f hf hI hμ hX hsurj

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- If `X ×[Y] h_a` is representable, then the projection `X ×[Y] h_a ⟶ h_a` is representable. -/
theorem relativelyRepresentable_pullback_snd
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) {a : BigFppfOver B S hS}
    (h : yoneda.obj a ⟶ Y) (hrep : (pullback f h).IsRepresentable) :
    yoneda.relativelyRepresentable (pullback.snd f h) := by
  have hfac : pullback.snd f h = (pullback f h).reprW.inv ≫
      yoneda.map (yoneda.preimage ((pullback f h).reprW.hom ≫ pullback.snd f h)) := by
    rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
  rw [hfac]
  exact MorphismProperty.comp_mem _ _ _ (Functor.relativelyRepresentable.of_isIso _ _)
    (Functor.relativelyRepresentable.map yoneda _)

/-- If `X ×[Y] h_a` has a Zariski covering as in `isRepresentable_of_zariskiCover_of_size_le`, then
the projection to `h_a` is representable. -/
private theorem relativelyRepresentable_pullback_snd_of_zariskiCover
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) {a : BigFppfOver B S hS}
    (h : yoneda.obj a ⟶ Y) (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y)
    {ι : Type u} {μ : Cardinal.{u}} (hι : #ι < B.cutoff) (hμ : μ < B.cutoff)
    (W : ι → BigFppfOver B S hS) (k : ∀ i, yoneda.obj (W i) ⟶ pullback f h)
    (hW : ∀ i, ((BigFppfOver.toScheme B S hS).obj (W i)).size ≤ μ)
    (hk : ∀ i, IsOpenImmersion B S hS (k i))
    (hksurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc k)) :
    yoneda.relativelyRepresentable (pullback.snd f h) :=
  relativelyRepresentable_pullback_snd f h
    (isRepresentable_of_zariskiCover_of_size_le B S hS
      (BigFppfOver.isSheaf_pullback_yoneda_obj f h hX hY) hι hμ W hW k hk hksurj)

/-- Effective descent for `P` along covering sieves holds if for each descent problem the sheaf
`X ×[Y] h_a` has a Zariski covering by representable open subfunctors, indexed by a set of
cardinality below the cutoff, whose sizes have a common bound below the cutoff.  See
[Stacks, Tag 02W8]. -/
theorem isEffectiveDescentAlongCoveringSieve_of_zariskiCover_of_size_le
    {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (H : ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
      ∀ ⦃a : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (T : Sieve a),
        T ∈ BigFppfOver.topology B S hS a →
        (∀ ⦃b : BigFppfOver B S hS⦄ (q : b ⟶ a), T q →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
            (pullback.snd f (yoneda.map q ≫ h))) →
        ∃ (ι : Type u) (μ : Cardinal.{u}), #ι < B.cutoff ∧ μ < B.cutoff ∧
          ∃ (W : ι → BigFppfOver B S hS) (k : ∀ i, yoneda.obj (W i) ⟶ pullback f h),
            (∀ i, ((BigFppfOver.toScheme B S hS).obj (W i)).size ≤ μ) ∧
            (∀ i, IsOpenImmersion B S hS (k i)) ∧
              Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc k)) :
    IsEffectiveDescentAlongCoveringSieve B S hS P := by
  intro X Y f hX hY a h T hTmem hall
  obtain ⟨ι, μ, hι, hμ, W, k, hW, hk, hksurj⟩ := H f hX hY h T hTmem hall
  exact presheaf_of_coveringSieve_of_descendsAlong h
    (relativelyRepresentable_pullback_snd_of_zariskiCover f h hX hY hι hμ W k hW hk hksurj)
    hTmem hall

/-- Let `g : h_U ⟶ G` be the base change of a surjective flat morphism `p : c ⟶ a` of the site along
`G ⟶ h_a`.  Then the sizes of all `V` with an open immersion `h_V ⟶ G` have a common bound below the
cutoff. -/
theorem exists_size_bound_of_flatChart {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {a c : BigFppfOver B S hS} {π : G ⟶ yoneda.obj a} {p : c ⟶ a}
    (hps : Surjective ((BigFppfOver.toScheme B S hS).map p))
    (hpf : Flat ((BigFppfOver.toScheme B S hS).map p))
    {U : BigFppfOver B S hS} {g : yoneda.obj U ⟶ G} {ρ : yoneda.obj U ⟶ yoneda.obj c}
    (sq : IsPullback g ρ π (yoneda.map p)) :
    ∃ μ : Cardinal.{u}, μ < B.cutoff ∧ ∀ (V : BigFppfOver B S hS)
      (k : yoneda.obj V ⟶ G), IsOpenImmersion B S hS k →
        ((BigFppfOver.toScheme B S hS).obj V).size ≤ μ := by
  have _ := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  have _ := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage (@Flat.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  exact ⟨_, Scheme.max_two_pow_mk_two_pow_size_lt_of_isStrongPrelimit B.cutoff_isStrongPrelimit
    U.left.property, fun V k hk ↦ size_le_of_isOpenImmersion_of_flatAtlas B S hS
      (MorphismProperty.of_isPullback sq.flip
        ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ p).2 hps))
      (MorphismProperty.of_isPullback sq.flip
        ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ p).2 hpf)) hk⟩

/-- Let `r : A ⟶ h_c` be the base change of `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`.  If `r` is
representable, then so is `A`, and `A ≅ h_U` is the base change of `h_c ⟶ h_a` along the projection
`X ×[Y] h_a ⟶ h_a`. -/
theorem exists_isPullback_reprX_pullback_snd {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a c : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a}
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A ⟶ X} {r : A ⟶ yoneda.obj c}
    (sq : IsPullback m r f (yoneda.map q ≫ h)) (hr : yoneda.relativelyRepresentable r) :
    ∃ (U : BigFppfOver B S hS) (e : yoneda.obj U ≅ A) (g : yoneda.obj U ⟶ pullback f h),
      IsPullback g (e.hom ≫ r) (pullback.snd f h) (yoneda.map q) := by
  have _ : A.IsRepresentable :=
    Functor.isRepresentable_of_relativelyRepresentable_of_target_isRepresentable r hr
  exact ⟨A.reprX, A.reprW, A.reprW.hom ≫ (IsPullback.of_hasPullback f h).lift m (r ≫ yoneda.map q)
    (by rw [sq.w, Category.assoc]), (sq.of_right' (IsPullback.of_hasPullback f h)).of_iso' A.reprW
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)⟩

/-- Let `r : A ⟶ h_c` be the base change of `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`, for a surjective
étale morphism `q : c ⟶ a`.  If `r` is representable, then the sizes of all `V` with an open
immersion `h_V ⟶ X ×[Y] h_a` have a common bound below the cutoff. -/
theorem exists_size_bound_of_descentDatum
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    {a c : BigFppfOver B S hS} (h : yoneda.obj a ⟶ Y) (q : c ⟶ a)
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q))
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (m : A ⟶ X) (r : A ⟶ yoneda.obj c)
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : yoneda.relativelyRepresentable r) :
    ∃ μ : Cardinal.{u}, μ < B.cutoff ∧ ∀ (V : BigFppfOver B S hS)
      (k : yoneda.obj V ⟶ pullback f h), IsOpenImmersion B S hS k →
        ((BigFppfOver.toScheme B S hS).obj V).size ≤ μ := by
  obtain ⟨U, e, g, sq'⟩ := exists_isPullback_reprX_pullback_snd sq hr
  exact exists_size_bound_of_flatChart hqs inferInstance sq'

/-- Let `r` be the base change of a morphism of sheaves `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`, for a
morphism `q : c ⟶ a` that is surjective, flat and locally of finite presentation, and let
`X ×[Y] h_a` have a Zariski covering by representable open subfunctors, indexed by a set of
cardinality below the cutoff.  If `r` has `P`, then so does the projection `X ×[Y] h_a ⟶ h_a`. -/
theorem presheaf_pullback_snd_of_zariskiCover_of_flat
    {P : MorphismProperty Scheme.{u}}
    [P.RespectsIso] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y)
    {a c : BigFppfOver B S hS} (h : yoneda.obj a ⟶ Y) (q : c ⟶ a)
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q))
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (m : A ⟶ X) (r : A ⟶ yoneda.obj c)
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf r)
    {ι : Type u} (hι : #ι < B.cutoff) (W : ι → BigFppfOver B S hS)
    (k : ∀ i, yoneda.obj (W i) ⟶ pullback f h) (hk : ∀ i, IsOpenImmersion B S hS (k i))
    (hksurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc k)) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h) := by
  obtain ⟨U, e, g, sq'⟩ := exists_isPullback_reprX_pullback_snd sq hr.rep
  obtain ⟨μ, hμ, hbound⟩ := exists_size_bound_of_flatChart hqs hqf sq'
  exact presheaf_of_surjectiveFlatChart_of_descendsAlong
    (relativelyRepresentable_pullback_snd_of_zariskiCover f h hX hY hι hμ W k
      (fun i ↦ hbound (W i) (k i) (hk i)) hk hksurj)
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ q).2 hqs)
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ q).2 hqf)
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ q).2 hqp)
    (sq.of_right' (IsPullback.of_hasPullback f h)) hr

/-- Let `r` be the base change of a morphism of sheaves `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`, for a
surjective étale morphism `q : c ⟶ a`, and let `X ×[Y] h_a` have a Zariski covering by representable
open subfunctors, indexed by a set of cardinality below the cutoff.  If `r` has `P`, then so does
the projection `X ×[Y] h_a ⟶ h_a`. -/
theorem presheaf_pullback_snd_of_zariskiCover_of_mk_lt_cutoff
    {P : MorphismProperty Scheme.{u}}
    [P.RespectsIso] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y)
    {a c : BigFppfOver B S hS} (h : yoneda.obj a ⟶ Y) (q : c ⟶ a)
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q))
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (m : A ⟶ X) (r : A ⟶ yoneda.obj c)
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf r)
    {ι : Type u} (hι : #ι < B.cutoff) (W : ι → BigFppfOver B S hS)
    (k : ∀ i, yoneda.obj (W i) ⟶ pullback f h) (hk : ∀ i, IsOpenImmersion B S hS (k i))
    (hksurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc k)) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h) :=
  presheaf_pullback_snd_of_zariskiCover_of_flat f hX hY h q hqs inferInstance inferInstance m r sq
    hr hι W k hk hksurj

/-- Effective descent for `P` along surjective étale morphisms holds if for each descent datum the
sheaf `X ×[Y] h_a` has a Zariski covering by representable open subfunctors, indexed by a set of
cardinality below the cutoff.  See [Stacks, Tag 02W8]. -/
theorem isEffectiveDescentAlongSurjectiveEtale_of_zariskiCover_of_mk_lt_cutoff
    {P : MorphismProperty Scheme.{u}}
    [P.RespectsIso] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (H : ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
      ∀ ⦃a c : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (q : c ⟶ a),
        Surjective ((BigFppfOver.toScheme B S hS).map q) →
        Etale ((BigFppfOver.toScheme B S hS).map q) →
        ∀ ⦃A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (m : A ⟶ X) (r : A ⟶ yoneda.obj c),
          IsPullback m r f (yoneda.map q ≫ h) →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf r →
          ∃ ι : Type u, #ι < B.cutoff ∧
            ∃ (W : ι → BigFppfOver B S hS) (k : ∀ i, yoneda.obj (W i) ⟶ pullback f h),
              (∀ i, IsOpenImmersion B S hS (k i)) ∧
                Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc k)) :
    IsEffectiveDescentAlongSurjectiveEtale B S hS P := by
  intro X Y f hX hY a c h q hqs hqe A m r sq hr
  obtain ⟨ι, hι, W, k, hk, hksurj⟩ := H f hX hY h q hqs hqe m r sq hr
  exact presheaf_pullback_snd_of_zariskiCover_of_mk_lt_cutoff f hX hY h q hqs hqe m r sq hr hι W k
    hk hksurj

/-- Whether `X ×[Y] h_b ⟶ h_b` has `P` depends only on the morphism `h_b ⟶ Y`. -/
theorem presheaf_pullback_snd_of_eq {P : MorphismProperty Scheme.{u}}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {b : BigFppfOver B S hS}
    {g g' : yoneda.obj b ⟶ Y} (hg : g = g')
    (H : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g)) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f g') := by
  subst hg
  exact H

/-- Let `f : X ⟶ Y` be a morphism of presheaves, `h : h_a ⟶ Y`, and `u : V ⟶ a` a morphism of the
site.  If the base change of `f` along `h_V ⟶ h_a ⟶ Y` has `P`, then the base change of
`X ×[Y] h_a ⟶ h_a` along `h_V ⟶ h_a` is `h_W ⟶ h_V` for a morphism `W ⟶ V` with `P`. -/
theorem exists_isPullback_restrict_of_presheaf {P : MorphismProperty Scheme.{u}}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    {a : BigFppfOver B S hS} (h : yoneda.obj a ⟶ Y)
    {V : BigFppfOver B S hS} (u : V ⟶ a)
    (hH : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
      (pullback.snd f (yoneda.map u ≫ h))) :
    ∃ (W : BigFppfOver B S hS) (pr : W ⟶ V) (k : yoneda.obj W ⟶ pullback f h),
      IsPullback k (yoneda.map pr) (pullback.snd f h) (yoneda.map u) ∧
        P ((BigFppfOver.toScheme B S hS).map pr) := by
  have _ : (pullback f (yoneda.map u ≫ h)).IsRepresentable :=
    Functor.isRepresentable_of_relativelyRepresentable_of_target_isRepresentable
      (pullback.snd f (yoneda.map u ≫ h)) hH.rep
  set e := (pullback f (yoneda.map u ≫ h)).reprW
  have hmap : yoneda.map (yoneda.preimage (e.hom ≫ pullback.snd f (yoneda.map u ≫ h))) =
      e.hom ≫ pullback.snd f (yoneda.map u ≫ h) := Functor.map_preimage _ _
  refine ⟨_, yoneda.preimage (e.hom ≫ pullback.snd f (yoneda.map u ≫ h)),
    e.hom ≫ (IsPullback.of_hasPullback f h).lift (pullback.fst f (yoneda.map u ≫ h))
      (pullback.snd f (yoneda.map u ≫ h) ≫ yoneda.map u)
      (by rw [pullback.condition, Category.assoc]),
    ?_,
    hH.property (𝟙 (yoneda.obj V)) e.hom _
      (IsPullback.of_horiz_isIso ⟨by rw [hmap, Category.comp_id]⟩)⟩
  rw [hmap]
  exact ((IsPullback.of_hasPullback f (yoneda.map u ≫ h)).of_right'
    (IsPullback.of_hasPullback f h)).of_iso' e (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp)
      (by simp) (by simp) (by simp)

/-- Let `π : F ⟶ h_a` be a morphism of presheaves whose base change along `h_V ⟶ h_a` is `h_W ⟶ h_V`
for a morphism `W ⟶ V` with `P`, for every affine `V` over `a`.  Then the affine opens of `a` give a
Zariski covering of `F` by representable open subfunctors, each with a morphism with `P` to an open
subscheme of `a`. -/
theorem exists_affineOpen_cover_isPullback {P : MorphismProperty Scheme.{u}}
    {a : BigFppfOver B S hS} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (π : F ⟶ yoneda.obj a)
    (hex : ∀ {V : BigFppfOver B S hS} (u : V ⟶ a),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
      ∃ (W : BigFppfOver B S hS) (pr : W ⟶ V) (k : yoneda.obj W ⟶ F),
        IsPullback k (yoneda.map pr) π (yoneda.map u) ∧
          P ((BigFppfOver.toScheme B S hS).map pr)) :
    ∃ (W : ((BigFppfOver.toScheme B S hS).obj a).affineOpens → BigFppfOver B S hS)
      (k : ∀ U, yoneda.obj (W U) ⟶ F), (∀ U, IsOpenImmersion B S hS (k U)) ∧
      Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) (Sigma.desc k) ∧
      ∀ U, ∃ (V : BigFppfOver B S hS) (u : V ⟶ a) (pr : W U ⟶ V),
        _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map u) ∧
          P ((BigFppfOver.toScheme B S hS).map pr) := by
  choose V u hu hurange hVaff using fun U ↦ BigFppfOver.exists_affineOpen_restrict B S hS a U
  have hucov : ∀ y : (BigFppfOver.toScheme B S hS).obj a,
      ∃ U, y ∈ Set.range ((BigFppfOver.toScheme B S hS).map (u U)) := by
    intro y
    have hy : y ∈ (⊤ : ((BigFppfOver.toScheme B S hS).obj a).Opens) := trivial
    rw [← iSup_affineOpens_eq_top] at hy
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
    exact ⟨U, by rw [hurange U]; exact hU⟩
  choose W pr k hpb hP using fun U ↦ hex (u U) (hVaff U)
  exact ⟨W, k, fun U ↦ isOpenImmersion_of_isPullback_yoneda_map B S hS (hu U) (hpb U),
    isLocallySurjective_sigmaDesc_of_openCover B S hS hu hucov hpb,
    fun U ↦ ⟨V U, u U, pr U, hu U, hP U⟩⟩

end Space

end AlgebraicGeometry
