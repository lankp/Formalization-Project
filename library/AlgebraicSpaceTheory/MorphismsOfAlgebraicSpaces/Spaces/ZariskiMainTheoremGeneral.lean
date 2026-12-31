/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiMainTheoremGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationAtlasChart
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Zariski's main theorem for a quasi-finite separated morphism of algebraic spaces

Let `f : X ⟶ Y` be a quasi-finite separated morphism of algebraic spaces over a scheme `S`.  The
normalization `X ⟶ Y' ⟶ Y` of `Y` in `X` exists, the canonical morphism `X ⟶ Y'` is a quasi-compact
open immersion, the morphism `Y' ⟶ Y` is integral, and `f` is quasi-affine.

The normalization is glued along a surjective étale chart `U ⟶ Y` of the target: the chart
normalizations `N(U ×_Y U) ⇉ N(U)` form an étale equivalence relation, whose quotient is `Y'`.

## Main results

* `AlgebraicGeometry.Space.NormalizationGluing.nonempty_normalizationIn`: the normalization of `Y`
  in `X` exists for `f` quasi-finite and separated.
* `AlgebraicGeometry.Space.zariskiMainTheorem`: Zariski's main theorem.

## References

* [Stacks Project, Tag 0ABS](https://stacks.math.columbia.edu/tag/0ABS)
* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
* [Stacks Project, Tag 035J](https://stacks.math.columbia.edu/tag/035J)
* [Stacks Project, Tag 0ABP](https://stacks.math.columbia.edu/tag/0ABP)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.NormalizationGluing

/-- The base change of a representable quasi-compact morphism along an object of the site is a
quasi-compact morphism of schemes. -/
theorem quasiCompact_map_snd_of_isQuasiCompact (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hrep : yoneda.relativelyRepresentable f) (hqc : IsQuasiCompact B S hS f)
    {V : BigFppfOver B S hS} (v : yoneda.obj V ⟶ Y) :
    QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd v)) :=
  ((presheaf_quasiCompact_iff_isQuasiCompact B S hS hrep).2 hqc).property v (hrep.fst v)
    (hrep.snd v) (hrep.isPullback v)

/-- The base change of a representable quasi-separated morphism of algebraic spaces along an object
of the site is a quasi-separated morphism of schemes. -/
theorem quasiSeparated_map_snd_of_isQuasiSeparated (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hrep : yoneda.relativelyRepresentable f) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hqs : IsQuasiSeparated B S hS f)
    {V : BigFppfOver B S hS} (v : yoneda.obj V ⟶ Y) :
    QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd v)) :=
  ((isQuasiSeparated_iff_presheaf B S hS f hX hY hrep).1 hqs).property v (hrep.fst v)
    (hrep.snd v) (hrep.isPullback v)

/-- Let `XW`, with projections `a` and `p`, represent the fibre product of a representable
`f : X ⟶ Y` and `w' : W ⟶ Y`.  The comparison of `XW` with the chosen fibre product induces an
isomorphism of chart normalizations. -/
private theorem isIso_chartNormMap_lift (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hrep : yoneda.relativelyRepresentable f) {W XW : BigFppfOver B S hS} {w' : yoneda.obj W ⟶ Y}
    {p : XW ⟶ W} {a : yoneda.obj XW ⟶ X} (hsq : IsPullback a (yoneda.map p) f w')
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w'))]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w'))]
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map p)]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map p)] :
    IsIso (chartNormMap B S hS (hrep.snd w') p (𝟙 W) (hrep.lift a p hsq.w)
      ((hrep.lift_snd _ _ hsq.w).trans (Category.comp_id p).symm)) := by
  obtain ⟨ι', hι'⟩ : ∃ ι' : hrep.pullback w' ⟶ XW, yoneda.map ι' =
      hsq.lift (hrep.fst w') (yoneda.map (hrep.snd w')) (hrep.isPullback w').w :=
    ⟨_, yoneda.map_preimage _⟩
  have hι'a : yoneda.map ι' ≫ a = hrep.fst w' := by
    rw [hι', hsq.lift_fst]
  have hι'p : ι' ≫ p = hrep.snd w' :=
    yoneda.map_injective (by rw [Functor.map_comp, hι', hsq.lift_snd])
  have h₁ : hrep.lift a p hsq.w ≫ ι' = 𝟙 XW := by
    refine yoneda.map_injective (hsq.hom_ext ?_ ?_)
    · rw [Functor.map_comp, Category.assoc, hι'a, hrep.lift_fst, CategoryTheory.Functor.map_id,
        Category.id_comp]
    · rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hι'p, hrep.lift_snd,
        Category.id_comp]
  have h₂ : ι' ≫ hrep.lift a p hsq.w = 𝟙 (hrep.pullback w') := by
    refine hrep.hom_ext ?_ ?_
    · rw [Functor.map_comp, Category.assoc, hrep.lift_fst, hι'a, CategoryTheory.Functor.map_id,
        Category.id_comp]
    · rw [Category.assoc, hrep.lift_snd, hι'p, Category.id_comp]
  exact ⟨_, chartNormMap_comp_eq_id B S hS p (hrep.snd w') (𝟙 W) ι'
      (hι'p.trans (Category.comp_id _).symm) (𝟙 W) (hrep.lift a p hsq.w) _ (Category.comp_id _) h₁,
    chartNormMap_comp_eq_id B S hS (hrep.snd w') p (𝟙 W) (hrep.lift a p hsq.w) _ (𝟙 W) ι'
      (hι'p.trans (Category.comp_id _).symm) (Category.comp_id _) h₂⟩

/-- A cartesian square over `W` on the normalization of the chosen fibre product of `f` and `w'`
gives one on the normalization of every other representing object `XW` of the fibre product. -/
private theorem isPullback_chartNormMap_lift_comp (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y N : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {ν : N ⟶ Y}
    (hrep : yoneda.relativelyRepresentable f) {W XW : BigFppfOver B S hS} {w' : yoneda.obj W ⟶ Y}
    {p : XW ⟶ W} {a : yoneda.obj XW ⟶ X} (hsq : IsPullback a (yoneda.map p) f w')
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map (hrep.snd w'))]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map (hrep.snd w'))]
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map p)]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map p)]
    {b : yoneda.obj (chartNorm B S hS (hrep.snd w')) ⟶ N}
    (hb : IsPullback b (yoneda.map (chartNormProj B S hS (hrep.snd w'))) ν w') :
    IsPullback (yoneda.map (chartNormMap B S hS (hrep.snd w') p (𝟙 W) (hrep.lift a p hsq.w)
      ((hrep.lift_snd _ _ hsq.w).trans (Category.comp_id p).symm)) ≫ b)
      (yoneda.map (chartNormProj B S hS p)) ν w' := by
  have := isIso_chartNormMap_lift B S hS hrep hsq
  have h : chartNormMap B S hS (hrep.snd w') p (𝟙 W) (hrep.lift a p hsq.w)
      ((hrep.lift_snd _ _ hsq.w).trans (Category.comp_id p).symm) ≫
        chartNormProj B S hS (hrep.snd w') = chartNormProj B S hS p := by
    rw [chartNormMap_comp_chartNormProj, Category.comp_id]
  refine IsPullback.of_iso hb (asIso (yoneda.map (chartNormMap B S hS (hrep.snd w') p (𝟙 W)
    (hrep.lift a p hsq.w) ((hrep.lift_snd _ _ hsq.w).trans (Category.comp_id p).symm)))).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · rw [Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp, ← Functor.map_comp_assoc, h]
    simp
  · simp
  · simp

/-- **The normalization in a representable quasi-compact quasi-separated morphism of algebraic
spaces exists.** It is glued from the chart normalizations along a surjective étale chart of the
target. -/
theorem nonempty_normalizationIn_of_isQuasiCompact_isQuasiSeparated (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hrep : yoneda.relativelyRepresentable f)
    (hqc : IsQuasiCompact B S hS f) (hqs : IsQuasiSeparated B S hS f) :
    Nonempty (NormalizationIn B S hS f) := by
  obtain ⟨U, w, hwsurj, hwet⟩ := hY.exists_atlas
  obtain ⟨R, pr₁, pr₂, hsq⟩ := exists_kernelPair_of_etale_atlas B S hS w hwet
  have _ {V : BigFppfOver B S hS} (v : yoneda.obj V ⟶ Y) :=
    quasiCompact_map_snd_of_isQuasiCompact B S hS hrep hqc v
  have _ {V : BigFppfOver B S hS} (v : yoneda.obj V ⟶ Y) :=
    quasiSeparated_map_snd_of_isQuasiSeparated B S hS hrep hX hY hqs v
  refine ⟨{ space := normQuot B S hS hrep w pr₁ pr₂ hsq
            isAlgebraicSpace := isAlgebraicSpace_normQuot B S hS hrep w pr₁ pr₂ hsq hwet
            toNorm := toNormQuot B S hS hrep w pr₁ pr₂ hsq hwet hX hwsurj
            fromNorm := normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY
            fac := toNormQuot_comp_normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hX hY hwsurj
            chart := ?_ }⟩
  intro W XW w' p a hw'et hsq' _ _
  have hw' : yoneda.relativelyRepresentable w' :=
    relativelyRepresentable_of_isAlgebraicSpace B S hS hY w'
  obtain ⟨bW, hbWpb, hbWunit⟩ := exists_chartMapToSpace B S hS hrep w pr₁ pr₂ hsq
    (isAlgebraicSpace_normQuot B S hS hrep w pr₁ pr₂ hsq hwet)
    (normQuotToBase B S hS hrep w pr₁ pr₂ hsq hwet hY)
    (toNormQuot B S hS hrep w pr₁ pr₂ hsq hwet hX hwsurj)
    (normQuotMap B S hS hrep w pr₁ pr₂ hsq)
    (isPullback_normQuotMap_self B S hS hrep w pr₁ pr₂ hsq hwet)
    (isPullback_normQuotMap B S hS hrep w pr₁ pr₂ hsq hwet hY)
    (chartFst_comp_toNormQuot B S hS hrep w pr₁ pr₂ hsq hwet hX hwsurj).symm
    hwsurj hwet hY w' hw'et (hw'.fst' w) (hw'.snd w) (hw'.isPullback' w)
  exact exists_chart_of_isPullback B S hS _ _ w' p a _
    (isPullback_chartNormMap_lift_comp B S hS hrep hsq' hbWpb)
    (by rw [← Functor.map_comp_assoc, chartNormUnit_comp_chartNormMap, Functor.map_comp_assoc,
      hbWunit, ← Category.assoc, hrep.lift_fst])

/-- **The normalization in a quasi-finite separated morphism of algebraic spaces exists.** -/
theorem nonempty_normalizationIn (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hqf : IsQuasiFinite B S hS f) (hsep : IsSeparated B S hS f) :
    Nonempty (NormalizationIn B S hS f) :=
  nonempty_normalizationIn_of_isQuasiCompact_isQuasiSeparated B S hS f hX hY
    (relativelyRepresentable_of_isLocallyQuasiFinite_isSeparated B S hS f hX hY hqf.1 hsep)
    hqf.2 (isQuasiSeparated_of_isSeparated B S hS hsep)

end AlgebraicGeometry.Space.NormalizationGluing

namespace AlgebraicGeometry.Space

/-- **Zariski's main theorem for algebraic spaces.** Let `f : X ⟶ Y` be a quasi-finite separated
morphism of algebraic spaces over a scheme `S`. Then `f` is quasi-affine, and the normalization of
`Y` in `X` exists: there is a factorization `X ⟶ Y' ⟶ Y` of `f` whose base change along every étale
scheme chart of `Y` is the relative normalization of that chart, in which `X ⟶ Y'` is a
quasi-compact open immersion and `Y' ⟶ Y` is integral. -/
@[stacks 0ABS, ega "III 4.4.12" "more general"]
theorem zariskiMainTheorem (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hqf : IsQuasiFinite B S hS f) (hsep : IsSeparated B S hS f) :
    IsQuasiAffineHom B S hS f ∧
      ∃ N : NormalizationIn B S hS f,
        N.toNorm ≫ N.fromNorm = f ∧
        IsOpenImmersion B S hS N.toNorm ∧
        IsQuasiCompact B S hS N.toNorm ∧
        IsIntegralHom B S hS N.fromNorm := by
  obtain ⟨N⟩ := NormalizationGluing.nonempty_normalizationIn B S hS f hX hY hqf hsep
  exact ⟨isQuasiAffineHom_of_isQuasiFinite_isSeparated hX hY hqf hsep,
    N, N.fac,
    N.isOpenImmersion_toNorm_of_isQuasiFinite_isSeparated hX hY hqf hsep,
    N.isQuasiCompact_toNorm_of_isQuasiFinite_isSeparated hX hY hqf hsep,
    N.isIntegralHom_fromNorm_of_isQuasiFinite_isSeparated hX hY hqf hsep⟩

end AlgebraicGeometry.Space

end
