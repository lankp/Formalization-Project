/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/ImmersionSchemeTheoreticallyDenseOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableAtlasTest
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImmersionFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactSchemeTheoreticImageDense
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticDensity.Density
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage

/-!
# An immersion is a dense open subspace of its scheme-theoretic image

Let $h \colon Z \to X$ be an immersion of algebraic spaces over `S` that is quasi-compact or has
reduced source, with scheme-theoretic image $\overline Z \subseteq X$.  Then $Z \to \overline Z$ is
an open immersion, its range is scheme-theoretically dense in $\overline Z$, and its image is dense
on points.

## Main results

* `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale_of_qc_or_reduced`:
  the scheme-theoretic image commutes with étale base change of the target.
* `AlgebraicGeometry.Space.isOpenImmersion_of_full_schemeTheoreticImage_of_qc_or_reduced`: an
  immersion whose scheme-theoretic image is the target is an open immersion.
* `AlgebraicGeometry.Space.isOpenImmersion_toSchemeTheoreticImage_of_qc_or_reduced`,
  `AlgebraicGeometry.Space.isOpenSubspace_range_toSchemeTheoreticImage_of_qc_or_reduced`,
  `Space.isSchemeTheoreticallyDense_range_toSchemeTheoreticImage_of_qc_or_reduced`,
  `AlgebraicGeometry.Space.denseRange_pointsMap_toSchemeTheoreticImage_of_qc_or_reduced`: the four
  assertions on $Z \to \overline Z$.

## References

* [Stacks Project, Tag 088G](https://stacks.math.columbia.edu/tag/088G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] pointTopology

/-! ### Étale localization under either hypothesis -/

section EtaleLocal

variable {Z X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The scheme-theoretic image of a morphism that is quasi-compact or has reduced source commutes
with étale base change of the target. -/
theorem schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale_of_qc_or_reduced
    (hZ : IsAlgebraicSpace B S hS Z) (hX : IsAlgebraicSpace B S hS X) (f : Z ⟶ X)
    (hq_or_hr : IsQuasiCompact B S hS f ∨
      HasEtaleLocalProperty B S hS Z (fun W : Scheme.{u} ↦ IsReduced W))
    (V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (g : V ⟶ X) (hV : IsAlgebraicSpace B S hS V)
    (hg : IsEtale B S hS g) :
    schemeTheoreticImageSubfunctor B S hS (pullback.snd f g) =
      (schemeTheoreticImageSubfunctor B S hS f).preimage g :=
  hq_or_hr.elim
    (fun hq ↦ schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale_of_isQuasiCompact'
      B S hS f g hZ hX hV hq hg)
    (fun hr ↦ schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale B S hS f g hZ hX hV hr hg)

end EtaleLocal

/-! ### Open immersions onto a full scheme-theoretic image -/

section Criterion

variable {Z X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The scheme-theoretic image of the second projection of a cartesian square is that of
`pullback.snd`. -/
private theorem schemeTheoreticImageSubfunctor_eq_of_isPullback
    {P Q R T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : P ⟶ R} {g : Q ⟶ R} {a : T ⟶ P} {b : T ⟶ Q}
    (hsq : IsPullback a b f g) :
    schemeTheoreticImageSubfunctor B S hS b =
      schemeTheoreticImageSubfunctor B S hS (pullback.snd f g) := by
  rw [← hsq.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback f g)]
  have : Epi (hsq.isoIsPullback _ _ (IsPullback.of_hasPullback f g)).hom :=
    @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _)
  exact schemeTheoreticImageSubfunctor_comp_of_epi B S hS _ _

/-- The inverse of the isomorphism of the source of a monomorphism with its range, followed by the
monomorphism, is the inclusion of the range. -/
private theorem asIso_toRange_inv_comp {P Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : P ⟶ Q)
    [Mono g] : (asIso (Subfunctor.toRange g)).inv ≫ g = (Subfunctor.range g).ι :=
  (Iso.inv_comp_eq _).2 (Subfunctor.toRange_ι _).symm

/-- A morphism of schemes over `S` whose scheme-theoretic image is the target has zero kernel ideal
sheaf. -/
private theorem ker_eq_bot_of_schemeTheoreticImageSubfunctor_yoneda_eq_top
    {A U : BigFppfOver B S hS} (m : A ⟶ U)
    (hfull : schemeTheoreticImageSubfunctor B S hS (yoneda.map m) = ⊤) :
    ((BigFppfOver.toScheme B S hS).map m).ker = ⊥ := by
  have hmem : (𝟙 U) ∈ (schemeTheoreticImageSubfunctor B S hS (yoneda.map m)).obj (op U) := by
    rw [hfull]
    trivial
  have hle := ker_le_of_mem_schemeTheoreticImageSubfunctor B S hS m (𝟙 U) hmem
  have hid : ((BigFppfOver.toScheme B S hS).map (𝟙 U)).ker = ⊥ := by
    rw [CategoryTheory.Functor.map_id]
    exact Scheme.Hom.ker_eq_bot_of_isIso _
  rw [hid] at hle
  exact le_bot_iff.1 hle

/-- An immersion of schemes with zero kernel ideal sheaf that is quasi-compact or has reduced source
is an open immersion. -/
private theorem isOpenImmersion_of_ker_eq_bot {V W : Scheme.{u}} (m : V ⟶ W)
    [AlgebraicGeometry.IsImmersion m]
    (hq_or_hr : QuasiCompact m ∨ IsReduced V) (hker : m.ker = ⊥) :
    AlgebraicGeometry.IsOpenImmersion m := by
  have : IsIso m.imageι := by
    rwa [AlgebraicGeometry.IsClosedImmersion.isIso_iff_ker_eq_bot, Scheme.Hom.imageι,
      Scheme.IdealSheafData.ker_subschemeι]
  have : AlgebraicGeometry.IsOpenImmersion m.toImage := isOpenImmersion_toImage m hq_or_hr
  rw [← Scheme.Hom.toImage_imageι m]
  infer_instance

/-- The base change of a representable morphism that is quasi-compact or has reduced source along an
étale chart of the target is quasi-compact or has reduced source. -/
private theorem quasiCompact_or_isReduced_of_etale {f : Z ⟶ X} (hZ : IsAlgebraicSpace B S hS Z)
    (hrep : yoneda.relativelyRepresentable f)
    (hq_or_hr : IsQuasiCompact B S hS f ∨
      HasEtaleLocalProperty B S hS Z (fun W : Scheme.{u} ↦ IsReduced W))
    {U : BigFppfOver B S hS} (φ : yoneda.obj U ⟶ X)
    (he : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf φ) :
    QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd φ)) ∨
      IsReduced ((BigFppfOver.toScheme B S hS).obj (hrep.pullback φ)) := by
  refine hq_or_hr.imp
    (fun hq ↦ (presheaf_quasiCompact_of_isQuasiCompact B S hS hrep hq).property_snd φ) fun hr ↦ ?_
  have : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact (exists_atlas_iff_forall_etale B S hS Z (fun W : Scheme.{u} ↦ IsReduced W) hZ).1 hr
    (hrep.pullback φ) (hrep.fst φ)
    (MorphismProperty.IsStableUnderBaseChange.of_isPullback (hrep.isPullback φ).flip he)

/-- An immersion that is quasi-compact or has reduced source and whose scheme-theoretic image is the
target is an open immersion. -/
theorem isOpenImmersion_of_full_schemeTheoreticImage_of_qc_or_reduced
    (hZ : IsAlgebraicSpace B S hS Z) (hX : IsAlgebraicSpace B S hS X) (f : Z ⟶ X)
    (hf : IsImmersion B S hS f)
    (hq_or_hr : IsQuasiCompact B S hS f ∨
      HasEtaleLocalProperty B S hS Z (fun W : Scheme.{u} ↦ IsReduced W))
    (hfull : schemeTheoreticImageSubfunctor B S hS f = ⊤) :
    IsOpenImmersion B S hS f := by
  obtain ⟨U, φ, hs, he⟩ := hX.exists_atlas
  have hrep : yoneda.relativelyRepresentable f := hf.rep
  have : AlgebraicGeometry.IsImmersion
    ((BigFppfOver.toScheme B S hS).map (hrep.snd φ)) := hf.property_snd φ
  have hfullm : schemeTheoreticImageSubfunctor B S hS (yoneda.map (hrep.snd φ)) = ⊤ := by
    rw [schemeTheoreticImageSubfunctor_eq_of_isPullback B S hS (hrep.isPullback φ),
      schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale_of_qc_or_reduced B S hS hZ hX f
        hq_or_hr _ φ (isAlgebraicSpace_yoneda B S hS U) (isEtale_of_presheaf_etale B S hS he),
      hfull, Subfunctor.preimage_eq_top_iff]
    exact le_top
  have : MorphismProperty.IsLocalAtTarget
      (@AlgebraicGeometry.IsOpenImmersion.{u}) Scheme.fppfPrecoverage :=
    MorphismProperty.IsLocalAtTarget.of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage
  exact (presheaf_inverseImage_iff_atlas_snd B S hS
    (@AlgebraicGeometry.IsOpenImmersion.{u}) f hrep U φ hs he).2
      (isOpenImmersion_of_ker_eq_bot _
        (quasiCompact_or_isReduced_of_etale B S hS hZ hrep hq_or_hr φ he)
        (ker_eq_bot_of_schemeTheoreticImageSubfunctor_yoneda_eq_top B S hS (hrep.snd φ) hfullm))

end Criterion

/-! ### Scheme-theoretic density from étale localization -/

section Density

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A subspace is scheme-theoretically dense if its scheme-theoretic closure is the whole space and
commutes with étale base change. -/
theorem isSchemeTheoreticallyDense_of_schemeTheoreticClosure_eq_top
    (U : Subfunctor X)
    (h3 : ∀ (V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (g : V ⟶ X),
      IsAlgebraicSpace B S hS V → IsEtale B S hS g →
        schemeTheoreticImageSubfunctor B S hS (pullback.snd U.ι g) =
          (schemeTheoreticImageSubfunctor B S hS U.ι).preimage g)
    (htop : schemeTheoreticClosure B S hS U = ⊤) :
    IsSchemeTheoreticallyDense B S hS U := by
  intro V hV φ hφ
  have htop' : schemeTheoreticImageSubfunctor B S hS U.ι = ⊤ := htop
  change schemeTheoreticImageSubfunctor B S hS (U.preimage φ).ι = ⊤
  rw [schemeTheoreticImageSubfunctor_eq_of_isPullback B S hS (Subfunctor.isPullback_preimage φ U),
    h3 V φ hV hφ, htop', Subfunctor.preimage_eq_top_iff]
  exact le_top

variable {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The range of a monomorphism that is quasi-compact or has reduced source is scheme-theoretically
dense if the scheme-theoretic image is the target. -/
theorem isSchemeTheoreticallyDense_range_of_qc_or_reduced
    (hZ : IsAlgebraicSpace B S hS Z) (hX : IsAlgebraicSpace B S hS X) (g : Z ⟶ X) [Mono g]
    (hq_or_hr : IsQuasiCompact B S hS g ∨
      HasEtaleLocalProperty B S hS Z (fun W : Scheme.{u} ↦ IsReduced W))
    (hfull : schemeTheoreticImageSubfunctor B S hS g = ⊤) :
    IsSchemeTheoreticallyDense B S hS (Subfunctor.range g) := by
  have hrangeAlg : IsAlgebraicSpace B S hS (Subfunctor.range g).toFunctor :=
    isAlgebraicSpace_of_iso B S hS (asIso (Subfunctor.toRange g)) hZ
  have hsq : IsPullback (asIso (Subfunctor.toRange g)).inv (Subfunctor.range g).ι g (𝟙 X) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, asIso_toRange_inv_comp]⟩
  have hcond : IsQuasiCompact B S hS (Subfunctor.range g).ι ∨
      HasEtaleLocalProperty B S hS (Subfunctor.range g).toFunctor
        (fun W : Scheme.{u} ↦ IsReduced W) :=
    hq_or_hr.imp (isQuasiCompact_of_isPullback B S hS hsq)
      (hasEtaleLocalProperty_of_isEtale B S hS hrangeAlg hZ
        (isEtale_of_isIso B S hS (asIso (Subfunctor.toRange g)).inv))
  have htop : schemeTheoreticClosure B S hS (Subfunctor.range g) = ⊤ := by
    change schemeTheoreticImageSubfunctor B S hS (Subfunctor.range g).ι = ⊤
    rwa [schemeTheoreticImageSubfunctor_congr_range B S hS (Subfunctor.range g).ι g hX
      (Subfunctor.range_ι _)]
  intro V hV k hk
  exact isSchemeTheoreticallyDense_of_schemeTheoreticClosure_eq_top B S hS _
    (schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale_of_qc_or_reduced B S hS hrangeAlg
      hX (Subfunctor.range g).ι hcond) htop hV k hk

end Density

/-! ### The morphism onto the scheme-theoretic image -/

section Main

variable {Z X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hZ : IsAlgebraicSpace B S hS Z) (hX : IsAlgebraicSpace B S hS X) (h : Z ⟶ X)
    (hh : IsImmersion B S hS h)
    (hq_or_hr : IsQuasiCompact B S hS h ∨
      HasEtaleLocalProperty B S hS Z (fun W : Scheme.{u} ↦ IsReduced W))

include hZ hX hh hq_or_hr

/-- An immersion that is quasi-compact or has reduced source is an open immersion onto its
scheme-theoretic image [Stacks Project, Tag 088G]. -/
theorem isOpenImmersion_toSchemeTheoreticImage_of_qc_or_reduced :
    IsOpenImmersion B S hS (toSchemeTheoreticImage B S hS h) := by
  have hC : IsClosedSubspace B S hS (schemeTheoreticImageSubfunctor B S hS h) :=
    isClosedSubspace_schemeTheoreticImageSubfunctor B S hS h hX
  have hsq : IsPullback (𝟙 Z) (toSchemeTheoreticImage B S hS h) h
      (schemeTheoreticImageSubfunctor B S hS h).ι :=
    isPullback_lift B S hS h (range_le_schemeTheoreticImageSubfunctor B S hS h)
  have _hsbc : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact isOpenImmersion_of_full_schemeTheoreticImage_of_qc_or_reduced B S hS hZ
    hC.1 (toSchemeTheoreticImage B S hS h) (MorphismProperty.of_isPullback hsq hh)
    (hq_or_hr.imp (isQuasiCompact_of_isPullback B S hS hsq) id)
    (schemeTheoreticImageSubfunctor_toSchemeTheoreticImage_eq_top B S hS h hX)

/-- The range of the morphism onto the scheme-theoretic image is an open subspace of the image
[Stacks Project, Tag 088G]. -/
theorem isOpenSubspace_range_toSchemeTheoreticImage_of_qc_or_reduced :
    IsOpenSubspace B S hS (Subfunctor.range (toSchemeTheoreticImage B S hS h)) := by
  have hopen := isOpenImmersion_toSchemeTheoreticImage_of_qc_or_reduced B S hS hZ hX h hh hq_or_hr
  have : Mono (toSchemeTheoreticImage B S hS h) :=
    mono_of_isOpenImmersion B S hS _ hopen
  refine ⟨isAlgebraicSpace_of_iso B S hS
    (asIso (Subfunctor.toRange (toSchemeTheoreticImage B S hS h))) hZ, ?_⟩
  rw [← asIso_toRange_inv_comp B S hS (toSchemeTheoreticImage B S hS h)]
  exact MorphismProperty.RespectsIso.precomp _ _ _ hopen

/-- The range of the morphism onto the scheme-theoretic image is scheme-theoretically dense in the
image [Stacks Project, Tag 088G]. -/
theorem isSchemeTheoreticallyDense_range_toSchemeTheoreticImage_of_qc_or_reduced :
    IsSchemeTheoreticallyDense B S hS
      (Subfunctor.range (toSchemeTheoreticImage B S hS h)) := by
  have hC : IsClosedSubspace B S hS (schemeTheoreticImageSubfunctor B S hS h) :=
    isClosedSubspace_schemeTheoreticImageSubfunctor B S hS h hX
  have hopen := isOpenImmersion_toSchemeTheoreticImage_of_qc_or_reduced B S hS hZ hX h hh hq_or_hr
  have : Mono (toSchemeTheoreticImage B S hS h) :=
    mono_of_isOpenImmersion B S hS _ hopen
  have hsqg : IsPullback (𝟙 Z) (toSchemeTheoreticImage B S hS h) h
      (schemeTheoreticImageSubfunctor B S hS h).ι :=
    isPullback_lift B S hS h (range_le_schemeTheoreticImageSubfunctor B S hS h)
  intro V hV k hk
  exact isSchemeTheoreticallyDense_range_of_qc_or_reduced B S hS hZ hC.1
    (toSchemeTheoreticImage B S hS h)
    (hq_or_hr.imp (isQuasiCompact_of_isPullback B S hS hsqg) id)
    (schemeTheoreticImageSubfunctor_toSchemeTheoreticImage_eq_top B S hS h hX) hV k hk

omit hh in
/-- The points of the source are dense in the points of the scheme-theoretic image
[Stacks Project, Tag 088G]. -/
theorem denseRange_pointsMap_toSchemeTheoreticImage_of_qc_or_reduced :
    DenseRange (pointsMap B S hS Z (toSchemeTheoreticImage B S hS h)) :=
  denseRange_pointsMap_toSchemeTheoreticImage B S hS h hX
    (schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale_of_qc_or_reduced B S hS hZ hX h
      hq_or_hr)

end Main

end AlgebraicGeometry.Space

end
