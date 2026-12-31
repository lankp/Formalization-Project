/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FlatChartStableOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseQuasiCompactDescent

/-!
# Descent along covering sieves: reduction to saturated quasi-compact opens

Effective descent along the covering sieves of an affine object holds if, for a surjective
flat morphism `p : c ⟶ a` of affine objects and a base change `h_U ⟶ G` of it, the open subfunctors
of `G` whose preimage in `U` is quasi-compact are representable.

## Main results

* `AlgebraicGeometry.Space.coveringSieveBody_affineFlatSource_of_representable`: descent along `p`.
* `AlgebraicGeometry.Space.coveringSieveBody_affineBase_of_representable`: descent along sieves.

## References

* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `P` be a property that descends along surjective flat morphisms locally of finite
presentation.  Assume that for every such morphism `p : c ⟶ a` of affine objects, every sheaf `G`
over `h_a`, and every base change `g : h_U ⟶ G` of `h_c ⟶ h_a` for which `U ⟶ c` has `P`, the open
subfunctors of `G` with quasi-compact preimage in `U` are representable.  Then effective descent for
`P` holds along `p`. -/
theorem coveringSieveBody_affineFlatSource_of_representable
    {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (H : ∀ ⦃G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄,
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) G →
      ∀ ⦃a c : BigFppfOver B S hS⦄ (π : G ⟶ yoneda.obj a) (p : c ⟶ a),
        IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        IsAffine ((BigFppfOver.toScheme B S hS).obj c) →
        Surjective ((BigFppfOver.toScheme B S hS).map p) →
        Flat ((BigFppfOver.toScheme B S hS).map p) →
        LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map p) →
        ∀ ⦃U : BigFppfOver B S hS⦄ (g : yoneda.obj U ⟶ G) (ρ : yoneda.obj U ⟶ yoneda.obj c),
          IsPullback g ρ π (yoneda.map p) →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf ρ →
          ∀ (W : Set (points B S hS G)) (b : BigFppfOver B S hS) (i : b ⟶ U)
            (k : yoneda.obj b ⟶ (openSubspaceOfPoints B S hS G W).toFunctor),
            _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i) →
            IsCompact (Set.range ((BigFppfOver.toScheme B S hS).map i)) →
            IsPullback k (yoneda.map i) (openSubspaceOfPoints B S hS G W).ι g →
            (openSubspaceOfPoints B S hS G W).toFunctor.IsRepresentable) :
    ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
      ∀ ⦃a c : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (p : c ⟶ a),
        IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        IsAffine ((BigFppfOver.toScheme B S hS).obj c) →
        Surjective ((BigFppfOver.toScheme B S hS).map p) →
        Flat ((BigFppfOver.toScheme B S hS).map p) →
        LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map p) →
        QuasiCompact ((BigFppfOver.toScheme B S hS).map p) →
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
          (pullback.snd f (yoneda.map p ≫ h)) →
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h) := by
  intro X Y f hX hY a c h p ha hc hps hpf hpp hpqc hH
  have hri := (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (P.inverseImage (BigFppfOver.toScheme B S hS))).respectsIso
  obtain ⟨U, e, g, sq⟩ := exists_isPullback_reprX_pullback_snd
    (IsPullback.of_hasPullback f (yoneda.map p ≫ h)) hH.rep
  obtain ⟨D, π₁, π₂, sqD, hπ₁⟩ := exists_isPullback_self_of_quasiCompact hpqc sq
  have hg := presheafIsOpenMap_of_isPullback_of_flat sq hpf hpp
  have hrepT : ∀ T : ((BigFppfOver.toScheme B S hS).obj U).affineOpens,
      (openSubspaceOfPoints B S hS (pullback f h)
        (pointsMap B S hS (yoneda.obj U) g ''
          (pointsToScheme B S hS U ⁻¹' (T : Set _)))).toFunctor.IsRepresentable := by
    intro T
    obtain ⟨b, i, kb, hi, hirange, hsqb⟩ :=
      exists_isPullback_ι_openSubspaceOfPoints_image B S hS _ hg T.1.isOpen
    exact H (BigFppfOver.isSheaf_pullback_yoneda_obj f h hX hY) (pullback.snd f h) p ha hc hps hpf
      hpp _ _ sq (MorphismProperty.RespectsIso.precomp _ _ _ hH) _ b i kb hi
      (hirange ▸ isCompact_preimage_image_pointsMap B S hS _ sqD hπ₁ T.1.isOpen T.2.isCompact) hsqb
  obtain ⟨ι, hι, W, k, hk, hksurj⟩ := exists_zariskiCover_affineOpens_of_chart B S hS _ hg
    (surjective_pointsMap_of_isPullback_of_surjective B S hS sq hps) hrepT
  exact presheaf_pullback_snd_of_zariskiCover_of_flat f hX hY h p hps hpf hpp _ _
    (IsPullback.of_hasPullback _ _) hH hι W k hk hksurj

/-- Let `P` be a property that is Zariski local on the target and descends along surjective flat
morphisms locally of finite presentation.  Assume that for every such morphism `p : c ⟶ a` of affine
objects, every sheaf `G` over `h_a` and every base change `h_U ⟶ G` of `h_c ⟶ h_a` for which `U ⟶ c`
has `P`, the open subfunctors of `G` with quasi-compact inverse image in `U` are representable.
Then effective descent for `P` holds along the covering sieves of affine objects. -/
theorem coveringSieveBody_affineBase_of_representable
    {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (H : ∀ ⦃G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄,
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) G →
      ∀ ⦃a c : BigFppfOver B S hS⦄ (π : G ⟶ yoneda.obj a) (p : c ⟶ a),
        IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        IsAffine ((BigFppfOver.toScheme B S hS).obj c) →
        Surjective ((BigFppfOver.toScheme B S hS).map p) →
        Flat ((BigFppfOver.toScheme B S hS).map p) →
        LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map p) →
        ∀ ⦃U : BigFppfOver B S hS⦄ (g : yoneda.obj U ⟶ G) (ρ : yoneda.obj U ⟶ yoneda.obj c),
          IsPullback g ρ π (yoneda.map p) →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf ρ →
          ∀ (W : Set (points B S hS G)) (b : BigFppfOver B S hS) (i : b ⟶ U)
            (k : yoneda.obj b ⟶ (openSubspaceOfPoints B S hS G W).toFunctor),
            _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i) →
            IsCompact (Set.range ((BigFppfOver.toScheme B S hS).map i)) →
            IsPullback k (yoneda.map i) (openSubspaceOfPoints B S hS G W).ι g →
            (openSubspaceOfPoints B S hS G W).toFunctor.IsRepresentable) :
    ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
      ∀ ⦃a : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (T : Sieve a),
        IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        T ∈ BigFppfOver.topology B S hS a →
        (∀ ⦃b : BigFppfOver B S hS⦄ (q : b ⟶ a), T q →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
            (pullback.snd f (yoneda.map q ≫ h))) →
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h) :=
  coveringSieveBody_affineBase_of_affineFlatSource
    (coveringSieveBody_affineFlatSource_of_representable H)

end AlgebraicGeometry.Space
