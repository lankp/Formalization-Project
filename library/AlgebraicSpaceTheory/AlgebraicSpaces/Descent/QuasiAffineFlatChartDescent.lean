/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiAffineFlatChartDescent.lean,
StacksFrontier/AlgebraicGeometry/Descent/StableOpenQuasiFiniteDescent.lean and
StacksFrontier/AlgebraicGeometry/Descent/QuasiAffineEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.FlatChartStableOpen
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafChartFromDiagonal
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite

/-!
# Effective descent of separated locally quasi-finite morphisms

A quasi-compact, separated and locally quasi-finite morphism locally of finite type is
quasi-affine, so effective descent of quasi-affine morphisms gives that of separated locally
quasi-finite morphisms locally of finite type.

## Main results

* `AlgebraicGeometry.Space.isRepresentable_openSubspaceOfPoints_of_affineFlatChart`
* `isEffectiveDescentAlongSurjectiveEtale_isSeparated_inf_locallyQuasiFinite_inf_lft`: descent along
  surjective étale morphisms.
* `AlgebraicGeometry.Space.isEffectiveDescentAlongCoveringSieve_monomorphisms_inf_lft`: descent of
  monomorphisms along covering sieves.

## References

* [Stacks Project, Tag 02LR](https://stacks.math.columbia.edu/tag/02LR)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `ρ : h_U ⟶ h_c` be separated, locally quasi-finite and locally of finite type with `c`
affine, and `b` a quasi-compact open subscheme of `U`.  Then `h_b ⟶ h_c` is quasi-affine. -/
private theorem presheaf_isQuasiAffineHom_comp_of_isCompact {U b c : BigFppfOver B S hS}
    (hc : IsAffine ((BigFppfOver.toScheme B S hS).obj c)) {ρ : yoneda.obj U ⟶ yoneda.obj c}
    (hρ : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
        MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf ρ) {i : b ⟶ U}
    (hi : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i))
    (hb : IsCompact (Set.range ((BigFppfOver.toScheme B S hS).map i))) :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map i ≫ ρ) := by
  have _ := isQuasiAffineHom_respectsIso.{u}
  have _ :=
    isSeparated_inf_locallyQuasiFinite_inf_locallyOfFiniteType_isStableUnderBaseChange.{u}
  obtain ⟨ρ, rfl⟩ := yoneda.map_surjective ρ
  obtain ⟨⟨_, _⟩, _⟩ := (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ ρ).1 hρ
  have _ : CompactSpace ((BigFppfOver.toScheme B S hS).obj b) :=
    ⟨hi.base_open.isEmbedding.isCompact_iff.2 (by rwa [Set.image_univ])⟩
  have _ : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj c) :=
    quasiSeparatedSpace_of_isAffine _
  rw [← Functor.map_comp]
  refine (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ (i ≫ ρ)).2 ?_
  rw [Functor.map_comp]
  exact isSeparated_inf_quasiFinite_le_isQuasiAffineHom _
    ⟨⟨⟨inferInstance, inferInstance⟩, inferInstance⟩, inferInstance⟩

/-- Let `G` be a sheaf over `h_a`, `p : c ⟶ a` a surjective flat morphism of affine objects locally
of finite presentation, and `g : h_U ⟶ G` its base change, with `U ⟶ c` separated, locally
quasi-finite and locally of finite type.  An open subfunctor of `G` with quasi-compact preimage in
`U` is representable.  See also [SGA 3, X 5.4]. -/
theorem isRepresentable_openSubspaceOfPoints_of_affineFlatChart
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G)
    {a c : BigFppfOver B S hS} (π : G ⟶ yoneda.obj a) (p : c ⟶ a)
    (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a))
    (hc : IsAffine ((BigFppfOver.toScheme B S hS).obj c))
    (hps : Surjective ((BigFppfOver.toScheme B S hS).map p))
    (hpf : Flat ((BigFppfOver.toScheme B S hS).map p))
    (hpp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map p))
    {U : BigFppfOver B S hS} {g : yoneda.obj U ⟶ G} {ρ : yoneda.obj U ⟶ yoneda.obj c}
    (sqg : IsPullback g ρ π (yoneda.map p))
    (hρ : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
        MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf ρ)
    {W : Set (points B S hS G)} {b : BigFppfOver B S hS} {i : b ⟶ U}
    (hi : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i))
    (hbqc : IsCompact (Set.range ((BigFppfOver.toScheme B S hS).map i)))
    {k : yoneda.obj b ⟶ (openSubspaceOfPoints B S hS G W).toFunctor}
    (hsqb : IsPullback k (yoneda.map i) (openSubspaceOfPoints B S hS G W).ι g) :
    (openSubspaceOfPoints B S hS G W).toFunctor.IsRepresentable := by
  have _ := isQuasiAffineHom_respectsIso.{u}
  have _ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _).respectsIso
  exact Functor.isRepresentable_of_relativelyRepresentable_of_target_isRepresentable _
    (MorphismProperty.snd_of_isPullback (IsPullback.id_horiz _) (IsPullback.of_hasPullback _ _)
      (presheaf_pullback_snd_isQuasiAffineHom_of_flatChart
        (isSheaf_openSubspaceOfPoints B S hS hG W) (BigFppfOver.isSheaf_yoneda_obj B S hS a)
        ha hc hps hpf hpp (h := 𝟙 (yoneda.obj a)) (m := k) (r := yoneda.map i ≫ ρ)
        (by rw [Category.comp_id]; exact hsqb.paste_vert sqg)
        (presheaf_isQuasiAffineHom_comp_of_isCompact hc hρ hi hbqc))).rep

/-- Separated locally quasi-finite morphisms locally of finite type descend effectively along
surjective étale morphisms of the big fppf site of `S`. -/
@[stacks 02W8 "effective descent along a surjective étale chart of the site"]
theorem isEffectiveDescentAlongSurjectiveEtale_isSeparated_inf_locallyQuasiFinite_inf_lft
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
        MorphismProperty Scheme.{u}) := by
  have _ := isSeparated_inf_locallyQuasiFinite_inf_locallyOfFiniteType_descendsAlong_fppf.{u}
  have _ := isSeparated_inf_locallyQuasiFinite_inf_locallyOfFiniteType_isStableUnderBaseChange.{u}
  have _ := MorphismProperty.IsStableUnderBaseChange.respectsIso
    (P := (@_root_.AlgebraicGeometry.IsSeparated.{u} ⊓ @LocallyQuasiFinite ⊓ @LocallyOfFiniteType :
      MorphismProperty Scheme.{u}))
  refine isEffectiveDescentAlongSurjectiveEtale_of_representable_of_affineBase ?_
  intro X Y f hX hY a c h q ha hc hqs hqe hqqc A m r sq hr U g ρ sqg T b i k hi hirange hcomp hsqb
  exact isRepresentable_openSubspaceOfPoints_of_affineFlatChart
    (BigFppfOver.isSheaf_pullback_yoneda_obj f h hX hY) (pullback.snd f h) q ha hc hqs
    inferInstance inferInstance sqg
    (MorphismProperty.snd_of_isPullback sqg (sq.of_right' (IsPullback.of_hasPullback f h)) hr) hi
    (hirange ▸ hcomp) hsqb

/-- Monomorphisms of schemes locally of finite type descend effectively along the covering sieves of
affine objects. -/
theorem coveringSieveBody_affineBase_monomorphisms_inf_lft :
    ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
      ∀ ⦃a : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (T : Sieve a),
        IsAffine ((BigFppfOver.toScheme B S hS).obj a) →
        T ∈ BigFppfOver.topology B S hS a →
        (∀ ⦃b : BigFppfOver B S hS⦄ (q : b ⟶ a), T q →
          ((MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType).inverseImage
            (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f (yoneda.map q ≫ h))) →
        ((MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType).inverseImage
          (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h) := by
  have _h1 := monomorphisms_inf_locallyOfFiniteType_isZariskiLocalAtTarget.{u}
  have _h2 := monomorphisms_inf_locallyOfFiniteType_descendsAlong_fppf.{u}
  refine coveringSieveBody_affineBase_of_representable ?_
  intro G hG a c π p ha hc hps hpf hpp U g ρ sqg hρ W b i k hi hbqc hsqb
  exact isRepresentable_openSubspaceOfPoints_of_affineFlatChart hG π p ha hc hps hpf hpp sqg
    (MorphismProperty.relative_monotone
      (MorphismProperty.monotone_inverseImage (BigFppfOver.toScheme B S hS)
        monomorphisms_inf_locallyOfFiniteType_le) _ hρ)
    hi hbqc hsqb

variable (B S hS) in
/-- Monomorphisms of schemes locally of finite type descend effectively along the covering sieves of
the big fppf site of `S`. -/
@[stacks 02W8 "monomorphisms locally of finite type, along covering sieves"]
theorem isEffectiveDescentAlongCoveringSieve_monomorphisms_inf_lft :
    IsEffectiveDescentAlongCoveringSieve B S hS
      (MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType) :=
  have := monomorphisms_inf_locallyOfFiniteType_isZariskiLocalAtTarget.{u}
  have := monomorphisms_inf_locallyOfFiniteType_descendsAlong_fppf.{u}
  isEffectiveDescentAlongCoveringSieve_of_affineBase_of_le_monomorphisms (fun _ _ _ hg ↦ hg.1)
    coveringSieveBody_affineBase_monomorphisms_inf_lft

end AlgebraicGeometry.Space
