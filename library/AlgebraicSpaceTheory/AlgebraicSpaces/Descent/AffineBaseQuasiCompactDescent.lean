/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineBaseQuasiCompactDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineSourceEtaleDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.PointSetCoverLocallySurjective

/-!
# Descent along étale morphisms: reduction to saturated quasi-compact opens

Let `r : A ⟶ h_c` be a descent datum along a surjective étale morphism `c ⟶ a` of affine
objects, and `A ≅ h_U`.  The descended sheaf `X ×[Y] h_a` is covered by the images of the affine
opens of `U`, and effective descent holds if these open subfunctors are representable.

## Main results

* `AlgebraicGeometry.Space.exists_isPullback_self_of_quasiCompact`
* `AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_of_representable_of_affineBase`

## References

* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
-/

@[expose] public section

open Cardinal CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `g : h_U ⟶ X ×[Y] h_a` be the base change of a quasi-compact morphism `q : c ⟶ a` of the
site along the projection to `h_a`.  Then the fibre product of `g` with itself is `h_D` for an
object `D` of the site, and its first projection `D ⟶ U` is quasi-compact. -/
theorem exists_isPullback_self_of_quasiCompact
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {a c : BigFppfOver B S hS}
    {h : yoneda.obj a ⟶ Y} {q : c ⟶ a}
    (hq : QuasiCompact ((BigFppfOver.toScheme B S hS).map q))
    {U : BigFppfOver B S hS} {g : yoneda.obj U ⟶ pullback f h}
    {ρ : yoneda.obj U ⟶ yoneda.obj c}
    (sqg : IsPullback g ρ (pullback.snd f h) (yoneda.map q)) :
    ∃ (D : BigFppfOver B S hS) (π₁ π₂ : D ⟶ U),
      IsPullback (yoneda.map π₁) (yoneda.map π₂) g g ∧
        QuasiCompact ((BigFppfOver.toScheme B S hS).map π₁) := by
  have _ := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have hmapρ : yoneda.map (yoneda.preimage ρ) = ρ := Functor.map_preimage _ _
  have sqsite : IsPullback (pullback.fst (yoneda.preimage ρ ≫ q) q)
      (pullback.snd (yoneda.preimage ρ ≫ q) q) (yoneda.preimage ρ ≫ q) q :=
    IsPullback.of_hasPullback _ _
  have sqY := sqsite.map (yoneda (C := BigFppfOver B S hS))
  have hleg : g ≫ pullback.snd f h = yoneda.map (yoneda.preimage ρ ≫ q) := by
    rw [sqg.w, Functor.map_comp, hmapρ]
  rw [← hleg] at sqY
  have hw : (yoneda.map (pullback.fst (yoneda.preimage ρ ≫ q) q) ≫ g) ≫ pullback.snd f h =
      yoneda.map (pullback.snd (yoneda.preimage ρ ≫ q) q) ≫ yoneda.map q := by
    rw [Category.assoc, sqY.w]
  refine ⟨_, pullback.fst (yoneda.preimage ρ ≫ q) q,
    yoneda.preimage (sqg.lift (yoneda.map (pullback.fst (yoneda.preimage ρ ≫ q) q) ≫ g)
      (yoneda.map (pullback.snd (yoneda.preimage ρ ≫ q) q)) hw), ?_, ?_⟩
  · rw [Functor.map_preimage]
    exact IsPullback.of_bot' sqY sqg
  · exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (sqsite.map (BigFppfOver.toScheme B S hS)).flip hq

/-- Let `P` be a property that descends along surjective flat morphisms locally of finite
presentation.  Effective descent for `P` along surjective étale morphisms holds if the following
does.  Let `r` be a descent datum along a surjective étale morphism `c ⟶ a` of affine objects,
`g : h_U ⟶ X ×[Y] h_a` the base change of `h_c ⟶ h_a`, `T` an affine open of `U`, and `b ⟶ U` the
open subscheme on the saturation of `T` for `g`, which is quasi-compact.  Then the open subfunctor
of `X ×[Y] h_a` on the image of `T` is representable.  See [Stacks, Tag 02W8]. -/
theorem isEffectiveDescentAlongSurjectiveEtale_of_representable_of_affineBase
    {P : MorphismProperty Scheme.{u}}
    [P.RespectsIso] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (H : ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
      ∀ ⦃a c : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (q : c ⟶ a),
        IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        IsAffine ((BigFppfOver.toScheme B S hS).obj c) →
        Surjective ((BigFppfOver.toScheme B S hS).map q) →
        Etale ((BigFppfOver.toScheme B S hS).map q) →
        QuasiCompact ((BigFppfOver.toScheme B S hS).map q) →
        ∀ ⦃A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (m : A ⟶ X) (r : A ⟶ yoneda.obj c),
          IsPullback m r f (yoneda.map q ≫ h) →
          (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf r →
          ∀ (U : BigFppfOver B S hS) (g : yoneda.obj U ⟶ pullback f h)
            (ρ : yoneda.obj U ⟶ yoneda.obj c),
            IsPullback g ρ (pullback.snd f h) (yoneda.map q) →
            ∀ (T : ((BigFppfOver.toScheme B S hS).obj U).affineOpens)
              (b : BigFppfOver B S hS) (i : b ⟶ U)
              (k : yoneda.obj b ⟶ (openSubspaceOfPoints B S hS (pullback f h)
                (pointsMap B S hS (yoneda.obj U) g ''
                  (pointsToScheme B S hS U ⁻¹'
                    (T : Set _)))).toFunctor),
              _root_.AlgebraicGeometry.IsOpenImmersion
                ((BigFppfOver.toScheme B S hS).map i) →
              Set.range ((BigFppfOver.toScheme B S hS).map i) =
                pointsToScheme B S hS U ''
                  (pointsMap B S hS (yoneda.obj U) g ⁻¹'
                    (pointsMap B S hS (yoneda.obj U) g ''
                      (pointsToScheme B S hS U ⁻¹'
                        (T : Set _)))) →
              IsCompact (pointsToScheme B S hS U ''
                (pointsMap B S hS (yoneda.obj U) g ⁻¹'
                  (pointsMap B S hS (yoneda.obj U) g ''
                    (pointsToScheme B S hS U ⁻¹'
                      (T : Set _))))) →
              IsPullback k (yoneda.map i)
                (openSubspaceOfPoints B S hS (pullback f h)
                  (pointsMap B S hS (yoneda.obj U) g ''
                    (pointsToScheme B S hS U ⁻¹'
                      (T : Set _)))).ι g →
                (openSubspaceOfPoints B S hS (pullback f h)
                  (pointsMap B S hS (yoneda.obj U) g ''
                    (pointsToScheme B S hS U ⁻¹'
                      (T : Set _)))).toFunctor.IsRepresentable) :
    IsEffectiveDescentAlongSurjectiveEtale B S hS P := by
  refine isEffectiveDescentAlongSurjectiveEtale_of_affineBase_affineSource ?_
  intro X Y f hX hY a c h q ha hc hqs hqe hqqc A m r sq hr
  obtain ⟨U, e, g, sq₃⟩ := exists_isPullback_reprX_pullback_snd sq hr.rep
  obtain ⟨D, π₁, π₂, sqD, hπ₁⟩ := exists_isPullback_self_of_quasiCompact hqqc sq₃
  have hg := presheafIsOpenMap_of_isPullback_of_etale B S hS sq₃ hqe
  have hrepT : ∀ T : ((BigFppfOver.toScheme B S hS).obj U).affineOpens,
      (openSubspaceOfPoints B S hS (pullback f h)
        (pointsMap B S hS (yoneda.obj U) g ''
          (pointsToScheme B S hS U ⁻¹' (T : Set _)))).toFunctor.IsRepresentable := by
    intro T
    obtain ⟨b, i, kb, hi, hirange, hsqb⟩ :=
      exists_isPullback_ι_openSubspaceOfPoints_image B S hS _ hg T.1.isOpen
    exact H f hX hY h q ha hc hqs hqe hqqc m r sq hr U g (e.hom ≫ r) sq₃ T b i kb hi
      hirange (isCompact_preimage_image_pointsMap B S hS _ sqD hπ₁ T.1.isOpen T.2.isCompact) hsqb
  obtain ⟨ι, hι, W, k, hk, hksurj⟩ := exists_zariskiCover_affineOpens_of_chart B S hS _ hg
    (surjective_pointsMap_of_isPullback_of_surjective B S hS sq₃ hqs) hrepT
  exact presheaf_pullback_snd_of_zariskiCover_of_mk_lt_cutoff f hX hY h q hqs hqe m r sq hr
    hι W k hk hksurj

end AlgebraicGeometry.Space
