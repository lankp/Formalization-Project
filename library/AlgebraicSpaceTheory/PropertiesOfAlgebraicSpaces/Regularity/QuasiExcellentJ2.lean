/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffineFromQuasiAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.JConditions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# Quasi-excellent algebraic spaces are J-2

The regular locus of a scheme locally of finite presentation over a quasi-compact quasi-separated
quasi-excellent algebraic space is open.  The condition J-2 passes to algebraic spaces locally of
finite presentation.

## Main results

* `DCAG.AlgebraicSpace.IsQuasiExcellentSpace.isJ2`: a quasi-compact quasi-separated
  quasi-excellent algebraic space is J-2.
* `DCAG.AlgebraicSpace.isJ2_of_isLocallyOfFinitePresentationHom`: permanence of J-2.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Remark 3.13.
* [GL26, Lemma 2.19]
* [Stacks] The Stacks Project, Tags 0HA8 and 07R3.

## Tags

quasi-excellent, J-2, regular locus, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For a surjective morphism `a : U ⟶ X` and its base change `W ⟶ T`, assumed étale, the regular
locus of `T` is open if that of `W` is: the latter maps onto it ([Lan26g, Remark 3.5]). -/
private theorem isOpen_regularLocus_of_isPullback {X : AlgebraicSpaces B S hS}
    {U W T : BigFppfOver B S hS} {p₁ : W ⟶ U} {p₂ : W ⟶ T} {a : yoneda.obj U ⟶ X.1}
    {f : AlgebraicGeometry.yonedaSpace B S hS T ⟶ X}
    (sq : IsPullback (yoneda.map p₁) (yoneda.map p₂) a f.hom) (hsurj : IsSurjective B S hS a)
    (hp₂ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) (yoneda.map p₂))
    (hW : IsOpen (regularLocus (AlgebraicGeometry.yonedaSpace B S hS W))) :
    IsOpen (regularLocus (AlgebraicGeometry.yonedaSpace B S hS T)) := by
  let s : AlgebraicGeometry.yonedaSpace B S hS W ⟶ AlgebraicGeometry.yonedaSpace B S hS T :=
    ObjectProperty.homMk (yoneda.map p₂)
  have hs : IsEtale B S hS s.hom := isEtale_of_presheaf_etale B S hS hp₂
  let a' : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X := ObjectProperty.homMk a
  let q₁ : AlgebraicGeometry.yonedaSpace B S hS W ⟶ AlgebraicGeometry.yonedaSpace B S hS U :=
    ObjectProperty.homMk (yoneda.map p₁)
  have sq' : IsPullback q₁ s a' f := IsPullback.of_map_of_faithful (ObjectProperty.ι _) sq
  have hs' : IsSurjective B S hS s.hom := isSurjective_of_isPullback B S hS sq' hsurj
  rw [← image_ptsMap_regularLocus s hs hs']
  exact isOpenMap_pointsMap_of_isEtale B S hS s.hom (AlgebraicGeometry.yonedaSpace B S hS W).2
    (AlgebraicGeometry.yonedaSpace B S hS T).2 hs _ hW

/-- **Remark 3.13** (`rmk:quasi-excellet_is_j-2`), second claim: a quasi-compact
quasi-separated quasi-excellent algebraic space is J-2.

Source statement: "Moreover, any quasi-compact quasi-separated quasi-excellent algebraic space $X$
is $J\textrm{-}2$." -/
@[paper Lan26g "rmk:quasi-excellet_is_j-2" "(J-2)"]
theorem IsQuasiExcellentSpace.isJ2 {X : AlgebraicSpaces B S hS}
    (h : IsQuasiExcellentSpace X) (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsQuasiSeparatedSpace X) : IsJ2 X := by
  intro T f hf
  -- an étale presentation `a : U ⟶ X` by an affine scheme, which is quasi-excellent, hence J-2
  obtain ⟨U, a, hUaff, hsurj, hetale⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hqc
  have het := presheaf_etale_of_isEtale B S hS hetale
  have hU := (isQuasiExcellentSpace_iff_forall_etale X).1 h U a het
  have := hU.isLocallyNoetherian
  -- `a` is quasi-affine ([GL26, Lemma 2.19]), so `W = U ×_X T` is a scheme, étale over `T` and
  -- locally of finite presentation over `U`
  have ha := presheaf_isQuasiAffineHom_iff.2 ⟨het.rep, isQuasiAffineHom_of_isQuasiAffine
    hqs U inferInstance (ObjectProperty.homMk a : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X)⟩
  let W := ha.rep.pullback f.hom
  let p₁ : W ⟶ U := ha.rep.fst' f.hom
  let p₂ : W ⟶ T := ha.rep.snd f.hom
  have sq : IsPullback (yoneda.map p₁) (yoneda.map p₂) a f.hom := ha.rep.isPullback' f.hom
  have hp₂ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)))
        (yoneda.map p₂) :=
    presheaf_yoneda_map_of_inverseImage B S hS Etale.etale_isStableUnderBaseChange _
      (het.property_snd f.hom)
  have : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map p₁) :=
    hf W U (yoneda.map p₂) a p₁ hp₂ het sq.w
  have hW : IsOpen (regularLocus (AlgebraicGeometry.yonedaSpace B S hS W)) :=
    (isOpen_regularLocus_yonedaSpace_iff_scheme W).2
      (hU.isJ2.isOpen_regularLocus ((BigFppfOver.toScheme B S hS).map p₁))
  exact isOpen_regularLocus_of_isPullback sq (isSurjective_of_presheafSurjective B S hS a hsurj)
    hp₂ hW

/-- An algebraic space locally of finite presentation over a J-2 algebraic space is J-2. -/
theorem isJ2_of_isLocallyOfFinitePresentationHom {X Y : AlgebraicSpaces B S hS} (h : IsJ2 X)
    (f : Y ⟶ X) (hf : IsLocallyOfFinitePresentationHom f) : IsJ2 Y :=
  fun T g hg ↦ h T (g ≫ f) (isLocallyOfFinitePresentation_comp B S hS
    (isAlgebraicSpace_yoneda B S hS T) Y.2 X.2 _ _ hg hf)

end DCAG.AlgebraicSpace
