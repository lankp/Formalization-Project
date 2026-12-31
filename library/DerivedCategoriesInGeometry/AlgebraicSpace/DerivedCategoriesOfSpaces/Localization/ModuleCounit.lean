/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.LocalizationCounit
public import SchemeTheory.Schemes.PullbackFromSpecStalk

/-!
# The counit of modules over the base change of the spectrum of a local ring, affine case

Let `T` and `U` be affine schemes, `p` a point of `T` and `U ⟶ T` a morphism.  The projection
`h : U ×_T Spec 𝒪_{T,p} ⟶ U` is induced by a localization of rings, so `h^*h_*M ⟶ M` is an
isomorphism for every quasi-coherent module `M`.

## Main results

* `DCAG.AlgebraicSpace.isIso_modulePullbackAdjunction_counit_app_of_isPullback_stalkHom`.

## References

* [Lan26g], proof of Lemma 4.8
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)

namespace DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `T` and `U` be affine schemes, `p` a point of `T` and `h : U' ⟶ U` the base change of
`l_p : Spec 𝒪_{T,p} ⟶ T` along a morphism `U ⟶ T`.  Then `h^*h_*M ⟶ M` is an isomorphism for every
quasi-coherent module `M`, because `h` is induced by a localization of rings. -/
theorem isIso_modulePullbackAdjunction_counit_app_of_isPullback_stalkHom (T U : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] (p : (BigFppfOver.toScheme B S hS).obj T)
    {U' : AlgebraicSpaces B S hS} {a : yonedaSpace B S hS U ⟶ yonedaSpace B S hS T}
    {h : U' ⟶ yonedaSpace B S hS U} {k : U' ⟶ yonedaSpace B S hS (stalkObject T p)}
    (sq : IsPullback h k a (stalkHom T p)) (hh : IsAffineHom B S hS h.hom)
    (M : Space.Modules.{u, u} B S hS U'.1 U'.2) (hM : M.IsQuasicoherentOnSite) :
    IsIso ((modulePullbackAdjunction B S hS h).counit.app M) := by
  have hrep := relativelyRepresentable_of_isAffineHom B S hS h hh
  let d := smallBaseChangeDiagram h hrep (idEtaleChart B S hS U)
  have hV : IsAffine (chartScheme d.V) := ‹IsAffine ((BigFppfOver.toScheme B S hS).obj U)›
  have hiso : IsIso d.U.1.hom := (hrep.isPullback (𝟙 (yoneda.obj U))).isIso_fst_of_isIso
  have sq₁ : IsPullback (yoneda.map d.g) (yoneda.map (yoneda.preimage (d.U.1.hom ≫ k.hom)))
      (yoneda.map (yoneda.preimage a.hom)) (yoneda.map (stalkObjectHom T p)) := by
    refine IsPullback.of_iso (AlgebraicSpaces.isPullback_hom _ _ _ sq) (asIso d.U.1.hom).symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · refine (Category.comp_id _).trans ((Iso.eq_inv_comp (asIso d.U.1.hom)).2 ?_)
      exact (hrep.w (𝟙 (yoneda.obj U))).trans (Category.comp_id _)
    · rw [yoneda.map_preimage]
      exact (Category.comp_id _).trans (IsIso.inv_hom_id_assoc d.U.1.hom _).symm
    · exact (Category.comp_id _).trans
        ((yoneda.map_preimage a.hom).symm.trans (Category.id_comp _).symm)
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  have : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    comp_preservesLimitsOfShape _ _
  have sq₂ := (sq₁.of_map_of_faithful yoneda).map (BigFppfOver.toScheme B S hS)
  obtain ⟨N, hN⟩ := Scheme.exists_isLocalization_appTop_of_isPullback_fromSpecStalk _ p sq₂
  have : _root_.AlgebraicGeometry.IsAffineHom
      ((BigFppfOver.toScheme B S hS).map (stalkObjectHom T p)) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsAffineHom
      (((BigFppfOver.toScheme B S hS).obj T).fromSpecStalk p))
  have hU : IsAffine (chartScheme d.U) := IsAffine.of_isPullback sq₂
  exact isIso_modulePullbackAdjunction_counit_app_of_isLocalization h d hU hV N hN M hM
    (isQuasicoherentOnSite_modulePushforward_of_isAffineHom B S hS h hh M hM)
    (bijective_modulePushforwardCounitApp_smallBaseChangeDiagram h hrep M _)

end DCAG.AlgebraicSpace
