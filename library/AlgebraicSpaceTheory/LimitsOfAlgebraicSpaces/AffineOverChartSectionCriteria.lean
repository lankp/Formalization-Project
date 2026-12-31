/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/AffineOverChartSectionCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineOpenImmersionAffineOver
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallBaseChangeOverMapPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRepresentable
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MorphismsOfSchemes.AmplePullback.Restriction
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleAffineBase.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleLocalGeneration.FromExtension
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteLocallyFreeBiprod

/-!
# Finite presentation of a space affine over a base, read on chart sections

Let `X` be a quasi-compact algebraic space and `Z` an algebraic space affine over `X`. Then `Z ⟶ X`
is of finite presentation if its direct-image algebra is of finite presentation over `𝒪_X` on every
affine étale chart of `X`.

## Main results

* `AlgebraicGeometry.Space.isFinitePresentation_of_isFinitePresentation_pushforwardAlgebra`: a space
  affine over a quasi-compact algebraic space is of finite presentation over it if its direct-image
  algebra is of finite presentation on the affine étale charts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A quasi-compact algebraic space has a surjective étale chart that is an affine scheme. -/
theorem exists_smallEtale_isAffine_surjective {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) :
    ∃ U : SmallEtale B S hS X.1, IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) ∧
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf U.1.hom := by
  obtain ⟨U₀, u, hUaff, husurj, huet⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).mp hXqc
  have hid : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map (𝟙 U₀)) :=
    (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      (@Etale.{u} : MorphismProperty Scheme.{u}) (𝟙 U₀)).2
      (by rw [CategoryTheory.Functor.map_id]; infer_instance)
  have huet' : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf u := by
    have h := huet U₀ (yoneda.map (𝟙 U₀)) hid
    rwa [CategoryTheory.Functor.map_id, Category.id_comp] at h
  exact ⟨⟨CostructuredArrow.mk u, huet'⟩, hUaff, husurj⟩

/-- If the direct image of the structure sheaf of `Z` is an algebra of finite presentation, then the
map on global functions of the base change of `Z ⟶ X` to an affine étale chart is of finite
presentation. -/
private theorem finitePresentation_appTop_of_isFinitePresentation_pushforwardAlgebra
    {X : AlgebraicSpaces B S hS} (Z : Over X)
    (hfp : (pushforwardAlgebra B S hS Z).IsFinitePresentation)
    (hZ : yoneda.relativelyRepresentable Z.hom.hom) (U : SmallEtale B S hS X.1)
    (hU : IsAffine (chartScheme U)) :
    RingHom.FinitePresentation
      ((BigFppfOver.toScheme B S hS).map (hZ.snd U.1.hom)).appTop.hom := by
  rw [← fSharp_app_comp_pushforwardAlgebraSectionsIso B S hS Z hZ U]
  have h₁ : RingHom.FinitePresentation
      ((smallEtaleRingedToposHom B S hS Z.hom).fSharp.hom.app (op U)).hom := hfp U hU
  have hbij : Function.Bijective
      (CommRingCat.Hom.hom (pushforwardAlgebraSectionsIso B S hS Z hZ U).hom) :=
    ConcreteCategory.bijective_of_isIso _
  have h₂ : RingHom.FinitePresentation
      (CommRingCat.Hom.hom (pushforwardAlgebraSectionsIso B S hS Z hZ U).hom) := by
    refine RingHom.FinitePresentation.of_surjective _ hbij.2 ?_
    rw [(RingHom.injective_iff_ker_eq_bot _).1 hbij.1]
    exact Submodule.fg_bot
  exact h₂.comp h₁

/-- A space affine over a quasi-compact algebraic space is of finite presentation over it if its
direct-image algebra is of finite presentation on the affine étale charts. -/
theorem isFinitePresentation_of_isFinitePresentation_pushforwardAlgebra
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1) (Z : AffineOver B S hS X)
    (hfp : (pushforwardAlgebra B S hS Z.obj).IsFinitePresentation) :
    IsFinitePresentation B S hS Z.obj.hom.hom := by
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨U, hUaff, husurj⟩ := exists_smallEtale_isAffine_surjective B S hS hXqc
  have hZaff := ((isAffineHom_tfae_of_isAlgebraicSpace B S hS Z.obj.hom.hom
    Z.obj.left.2 X.2).out 2 1).mp Z.property
  have hZ : yoneda.relativelyRepresentable Z.obj.hom.hom := hZaff.2.rep
  have : IsAffine (T.obj (hZ.pullback U.1.hom)) :=
    @isAffine_of_isAffineHom _ _ (T.map (hZ.snd U.1.hom))
      (hZaff.2.property U.1.hom (hZ.fst U.1.hom) (hZ.snd U.1.hom) (hZ.isPullback U.1.hom)) hUaff
  have hq₀ := hZ.isPullback U.1.hom
  refine ⟨?_, isQuasiCompact_of_isAffineHom B S hS Z.obj.hom.hom Z.obj.left.2 X.2 Z.property,
    isQuasiSeparated_of_isAffineHom B S hS Z.obj.hom.hom Z.obj.left.2 X.2 Z.property⟩
  have hlfp : LocallyOfFinitePresentation (T.map (hZ.snd U.1.hom)) :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)).mpr
      (finitePresentation_appTop_of_isFinitePresentation_pushforwardAlgebra B S hS Z.obj hfp hZ U
        hUaff)
  have : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  exact (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS
    (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u})
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget Z.obj.left.2 X.2
    Z.obj.hom.hom).2
    ⟨hZ.pullback U.1.hom, U.1.left, hZ.fst U.1.hom, U.1.hom, hZ.snd U.1.hom,
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hq₀.flip U.2, U.2,
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hq₀.flip husurj, hq₀.w.symm, hlfp⟩

end AlgebraicGeometry.Space

end
