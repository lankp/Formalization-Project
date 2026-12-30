/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineCounit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Localization.ModuleCounit
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Descent.EtaleLocal.Properties
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.MorphismProperties

/-!
# The counit along the base change of the spectrum of a local ring

Let `T` be an affine scheme, `p` a point of `T` and `Y ⟶ T` a quasi-compact morphism from an
algebraic space.  The projection `g : Y ×_T Spec 𝒪_{T,p} ⟶ Y` is flat and affine,
and `Lg^*Rg_* ⟶ 1` is an isomorphism on `D_qc` ([Lan26g, Lemma 4.8]).

## Main results

* `DCAG.AlgebraicSpace.isAffineHom_stalkHom`: the morphism `Spec 𝒪_{T,p} ⟶ T` is affine for
  `T` affine.
* `DCAG.AlgebraicSpace.isIso_pullPushAdj_counit_app_of_isPullback_stalkHom`: [Lan26g, Lemma
  4.8], first assertion.

## References

* [Lan26g]
* [Stacks Project, Tag 01SG](https://stacks.math.columbia.edu/tag/01SG)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The morphism of schemes underlying `stalkObjectHom T p` is the canonical one. -/
theorem toScheme_map_stalkObjectHom (T : BigFppfOver B S hS)
    (p : (BigFppfOver.toScheme B S hS).obj T) :
    (BigFppfOver.toScheme B S hS).map (stalkObjectHom T p) =
      ((BigFppfOver.toScheme B S hS).obj T).fromSpecStalk p := rfl

/-- The morphism `l_p : Spec 𝒪_{T,p} ⟶ T` is affine for `T` affine (Stacks 01SG). -/
theorem isAffineHom_stalkHom (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (p : (BigFppfOver.toScheme B S hS).obj T) :
    IsAffineHom B S hS (stalkHom T p).hom :=
  isAffineHom_of_presheaf ((presheaf_yoneda_map_iff B S hS
    (P := @_root_.AlgebraicGeometry.IsAffineHom.{u}) inferInstance _).2
      (inferInstanceAs (_root_.AlgebraicGeometry.IsAffineHom
        (((BigFppfOver.toScheme B S hS).obj T).fromSpecStalk p))))

/-- **Lemma 4.8** (`lem:counit_isomorphism_for_localization`), first assertion: let `T` be an affine
scheme, `p` a point of `T`, `f : Y ⟶ T` a quasi-compact morphism from an algebraic space and
`g : Y' ⟶ Y` the base change of `l_p : Spec 𝒪_{T,p} ⟶ T` along `f`.  Then the counit
`Lg^*Rg_*E ⟶ E` is an isomorphism for every `E ∈ D_qc(Y')`.

Source statement: Let $f\colon Y \to X$ be a finitely presented morphism to an affine Noetherian
scheme from an algebraic space.  Denote by $l_p \colon \operatorname{Spec}(\mathcal{O}_{X,p}) \to X$
the canonical morphism induced by some $p\in |X|$.  Form the fibered square [...].  Then the counit
$\mathbf{L}g_p^\ast \mathbf{R}(g_p)_\ast \to 1$ is an isomorphism on
$D_{\operatorname{qc}}(Y\times_X\operatorname{Spec}(\mathcal{O}_{X,p}))$.

The statement here is more general: `T` need not be Noetherian and `f` is only quasi-compact.  On an
étale presentation `U ⟶ Y` by an affine scheme the base change of `l_p` is induced by a localization
of rings and the assertion is `isIso_modulePullbackAdjunction_counit_app_of_isPullback_stalkHom`; it
descends to `Y` by `isIso_pullPushAdj_counit_app_of_isPullback`. -/
@[paper Lan26g "lem:counit_isomorphism_for_localization" "(counit)"]
theorem isIso_pullPushAdj_counit_app_of_isPullback_stalkHom (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] (p : (BigFppfOver.toScheme B S hS).obj T)
    {Y Y' : AlgebraicSpaces B S hS} {f : Y ⟶ yonedaSpace B S hS T} {g : Y' ⟶ Y}
    {f' : Y' ⟶ yonedaSpace B S hS (stalkObject T p)}
    (sq : IsPullback g f' f (stalkHom T p)) (hf : IsQuasiCompact B S hS f.hom)
    (E : D B S hS Y') (hE : Dqc Y' E) : IsIso ((pullPushAdj g).counit.app E) := by
  have hgaff : IsAffineHom B S hS g.hom :=
    IsAffineHom.of_isPullback (AlgebraicSpaces.isPullback_hom _ _ _ sq.flip)
      (isAffineHom_stalkHom T p)
  have hgfl : IsFlat B S hS g.hom :=
    (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq.flip (isFlat_stalkHom T p)
  have hY : IsQuasiCompactSpace B S hS Y.1 := by
    have hT : CompactSpace ((BigFppfOver.toScheme B S hS).obj T) := inferInstance
    exact isQuasiCompactSpace_of_iso B S hS (asIso (pullback.snd (𝟙 _) f.hom))
      (hf _ (isAlgebraicSpace_yoneda B S hS T) (isQuasiCompactSpace_yoneda_obj B S hS hT) (𝟙 _))
  obtain ⟨U, c, hU, hcs, hce⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS Y.1 Y.2).1 hY
  let s : yonedaSpace B S hS U ⟶ Y := ObjectProperty.homMk c
  have sq' : IsPullback (pullback.fst g s) (pullback.snd g s) g s := IsPullback.of_hasPullback g s
  have hhaff := IsAffineHom.of_isPullback (AlgebraicSpaces.isPullback_hom _ _ _ sq') hgaff
  refine isIso_pullPushAdj_counit_app_of_isPullback sq'
    (isQuasiCompact_of_isAffineHom_hom g hgaff)
    (isQuasiSeparated_of_isAffineHom_hom g hgaff) hgfl
    ((isFlat_isStableUnderBaseChange B S hS).of_isPullback sq'.flip (isFlat_of_isEtale B S hS hce))
    (isSurjective_of_isPullback B S hS sq'.flip (isSurjective_of_presheafSurjective B S hS c hcs))
    (fun F hF ↦ isIso_pullPushAdj_counit_app_of_forall_isQuasicoherentOnSite _
      ((isFlat_isStableUnderBaseChange B S hS).of_isPullback sq' hgfl) hhaff
      (fun M hM ↦ isIso_modulePullbackAdjunction_counit_app_of_isPullback_stalkHom T U p
        (sq'.flip.paste_vert sq) hhaff M hM) F hF) E hE

end DCAG.AlgebraicSpace
