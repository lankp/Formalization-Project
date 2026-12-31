/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupRelativeProj.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.IdealSheafDataFromCartesian
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelativeProjGlueing
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisor
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.BaseChangeGluing
public import SchemeTheory.Divisors.ReesPullbackFlat

/-!
# The blowup of an algebraic space as a relative `Proj`

Let `Z` be a closed subspace of an algebraic space `X` with defining ideal sheaf `𝓘` and `(U, R)` an
étale presentation of `X`. The blowups `P_U` of `U` and `P_R` of `R` in the inverse images of `Z`
are the relative `Proj` of the Rees algebras `⨁ₙ 𝓘ⁿ`, and `P_R` is the base change of `P_U` along
both maps `R ⇉ U`. If `P_R ⇉ P_U` is an equivalence relation, its quotient is the blowup of `X` in
`Z`.

## Main definitions

* `DCAG.Blowup.reesSituationBaseChange` is the morphism from the relative `Proj` of the Rees algebra
  of an inverse image ideal sheaf to that of the ideal sheaf, for a flat morphism of schemes.
* `AlgebraicGeometry.Space.presentationChart` and
  `AlgebraicGeometry.Space.presentationRelationChart` are `U` and `R` as étale charts of `X`.
* `AlgebraicGeometry.Space.reesProjChart` and `AlgebraicGeometry.Space.reesProjRelation` are `P_U`
  and `P_R`.
* `AlgebraicGeometry.Space.reesGlueingData` is the glueing datum of the blowup.
* `AlgebraicGeometry.Space.blowUpAlong`, `AlgebraicGeometry.Space.blowUpAlongHom` and
  `AlgebraicGeometry.Space.exceptionalDivisor` are the blowup of `X` in `Z`, its morphism to `X` and
  its exceptional divisor.

## Main results

* `DCAG.Blowup.isPullback_reesSituationBaseChange`: the relative `Proj` of the Rees algebra commutes
  with flat base change.
* `AlgebraicGeometry.Space.isPullback_reesProjSource` and
  `AlgebraicGeometry.Space.isPullback_reesProjTarget`: `P_R` is the base change of `P_U`.

## Implementation notes

That `P_R ⇉ P_U` is an equivalence relation is an argument here. It holds by
`AlgebraicGeometry.Space.isEquivalenceRelation_post_reesProj`.

## References

* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
* [Stacks Project, Tag 084C](https://stacks.math.columbia.edu/tag/084C)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Blowup

/-! ### The base change of the relative Proj of a Rees algebra -/

/-- The comparison of the inverse image of the Rees algebra of `I` with the Rees algebra of the
inverse image `J` of `I`. -/
def reesSituationTransportedPullbackHom {Z X : Scheme.{u}} (g : Z ⟶ X)
    (I : X.IdealSheafData) {J : Z.IdealSheafData} (h : I.comap g = J) :
    SheafOfModules.GradedAlgebra.UnitalHom
      (DCAG.Conormal.gradedPullback g (reesSituation I).algebra)
      (reesSituation J).algebra :=
  h ▸ reesSituationGradedPullbackHom g I

/-- For a flat morphism the comparison of Rees algebras is an isomorphism in every degree. -/
lemma isIso_reesSituationTransportedPullbackHom_app {Z X : Scheme.{u}} (g : Z ⟶ X)
    [AlgebraicGeometry.Flat g] (I : X.IdealSheafData) {J : Z.IdealSheafData}
    (h : I.comap g = J) (m : ℕ) :
    IsIso ((reesSituationTransportedPullbackHom g I h).app (m : ℤ)) := by
  subst h
  exact isIso_reesSituationGradedPullbackHom_app g I m

/-- For a flat morphism `g : Z ⟶ X` of schemes and an ideal sheaf `J` on `Z` that is the inverse
image of `I`, the morphism `Proj_Z(⨁ₙ Jⁿ) ⟶ Proj_X(⨁ₙ Iⁿ)`. -/
def reesSituationBaseChange {Z X : Scheme.{u}} (g : Z ⟶ X)
    [AlgebraicGeometry.Flat g] (I : X.IdealSheafData) {J : Z.IdealSheafData}
    (h : I.comap g = J) :
    (reesSituation J).relativeProj ⟶ (reesSituation I).relativeProj :=
  DCAG.RelativeProj.Situation.relativeProjBaseChange g
    (reesSituationTransportedPullbackHom g I h)
    (fun m ↦ isIso_reesSituationTransportedPullbackHom_app g I h m)

/-- For a flat morphism `g : Z ⟶ X` of schemes, `Proj_Z(⨁ₙ (I 𝒪_Z)ⁿ)` is the base change of
`Proj_X(⨁ₙ Iⁿ)` along `g`. -/
theorem isPullback_reesSituationBaseChange {Z X : Scheme.{u}} (g : Z ⟶ X)
    [AlgebraicGeometry.Flat g] (I : X.IdealSheafData) {J : Z.IdealSheafData}
    (h : I.comap g = J) :
    IsPullback (reesSituationBaseChange g I h) (reesSituation J).relativeProjToBase
      (reesSituation I).relativeProjToBase g :=
  @DCAG.RelativeProj.Situation.isPullback_relativeProjBaseChange
    (reesSituation I) (reesSituation J) g (reesSituationTransportedPullbackHom g I h)
    (fun m ↦ isIso_reesSituationTransportedPullbackHom_app g I h m)

/-- The morphism `reesSituationBaseChange` lies over `g`. -/
theorem reesSituationBaseChange_comp_relativeProjToBase {Z X : Scheme.{u}} (g : Z ⟶ X)
    [AlgebraicGeometry.Flat g] (I : X.IdealSheafData) {J : Z.IdealSheafData}
    (h : I.comap g = J) :
    reesSituationBaseChange g I h ≫ (reesSituation I).relativeProjToBase =
      (reesSituation J).relativeProjToBase ≫ g :=
  (isPullback_reesSituationBaseChange g I h).w

end DCAG.Blowup

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

/-! ### The maps of an étale presentation -/

/-- The source map of the relation of an étale presentation is flat. -/
theorem flat_toScheme_map_presentation_source (P : Presentation B S hS X.obj X.property) :
    AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map P.source) :=
  have := etale_toScheme_map_presentation_source P
  inferInstance

/-- The target map of the relation of an étale presentation is flat. -/
theorem flat_toScheme_map_presentation_target (P : Presentation B S hS X.obj X.property) :
    AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map P.target) :=
  have := etale_toScheme_map_presentation_target P
  inferInstance

variable (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
  (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
  (P : Presentation B S hS X.obj X.property)

/-- The scheme `U` of an étale presentation `(U, R)` of `X`, as an étale chart of `X`. -/
def presentationChart : SmallEtale B S hS X.obj := ⟨CostructuredArrow.mk P.toSpace, P.etale⟩

/-- The scheme `R` of an étale presentation `(U, R)` of `X`, as an étale chart of `X`. -/
def presentationRelationChart : SmallEtale B S hS X.obj :=
  ⟨CostructuredArrow.mk (yoneda.map P.source ≫ P.toSpace),
    etale_comp_of_scheme B S hS P.source P.toSpace
      (etale_toScheme_map_presentation_source P) P.etale⟩

/-- The source map `R ⟶ U`, as a morphism of étale charts. -/
def presentationRelationSourceHom : presentationRelationChart P ⟶ presentationChart P :=
  ObjectProperty.homMk (CostructuredArrow.homMk P.source rfl)

/-- The target map `R ⟶ U`, as a morphism of étale charts. -/
def presentationRelationTargetHom : presentationRelationChart P ⟶ presentationChart P :=
  ObjectProperty.homMk (CostructuredArrow.homMk P.target P.isPullback.w)

/-! ### The Rees algebras on the presenting scheme and on the relation scheme -/

/-- The ideal sheaf on `U` given by a quasi-coherent ideal sheaf on `X`. -/
abbrev reesChartIdeal : ((BigFppfOver.toScheme B S hS).obj P.U).IdealSheafData :=
  idealSheafDataOfChart B S hS X N hN (presentationChart P)

/-- The ideal sheaf on `R` given by a quasi-coherent ideal sheaf on `X`. -/
abbrev reesRelationIdeal : ((BigFppfOver.toScheme B S hS).obj P.R).IdealSheafData :=
  idealSheafDataOfChart B S hS X N hN (presentationRelationChart P)

/-- The Rees algebra of the ideal sheaf on `U`. -/
abbrev reesChartSituation : DCAG.RelativeProj.Situation.{u} :=
  DCAG.Blowup.reesSituation (reesChartIdeal N hN P)

/-- The Rees algebra of the ideal sheaf on `R`. -/
abbrev reesRelationSituation : DCAG.RelativeProj.Situation.{u} :=
  DCAG.Blowup.reesSituation (reesRelationIdeal N hN P)

/-- The inverse image along the source map of the ideal sheaf on `U` is the ideal sheaf on `R`. -/
theorem comap_reesChartIdeal_source :
    (reesChartIdeal N hN P).comap ((BigFppfOver.toScheme B S hS).map P.source) =
      reesRelationIdeal N hN P :=
  comap_idealSheafDataOfChart B S hS X N hN (presentationRelationSourceHom P)

/-- The inverse image along the target map of the ideal sheaf on `U` is the ideal sheaf on `R`. -/
theorem comap_reesChartIdeal_target :
    (reesChartIdeal N hN P).comap ((BigFppfOver.toScheme B S hS).map P.target) =
      reesRelationIdeal N hN P :=
  comap_idealSheafDataOfChart B S hS X N hN (presentationRelationTargetHom P)

/-! ### The two relative `Proj` as objects of the site -/

variable (hcU : B.Contains (reesChartSituation N hN P).relativeProj)
  (hcR : B.Contains (reesRelationSituation N hN P).relativeProj)

/-- The relative `Proj` `P_U` of the Rees algebra on `U`, as an object of the site. -/
def reesProjChart : BigFppfOver B S hS :=
  siteObject B S hS hcU
    ((reesChartSituation N hN P).relativeProjToBase ≫ B.inclusion.map P.U.hom)

/-- The relative `Proj` `P_R` of the Rees algebra on `R`, as an object of the site. -/
def reesProjRelation : BigFppfOver B S hS :=
  siteObject B S hS hcR
    ((reesRelationSituation N hN P).relativeProjToBase ≫ B.inclusion.map P.R.hom)

/-- The structure morphism `P_U ⟶ U`. -/
def reesProjChartHom : reesProjChart N hN P hcU ⟶ P.U :=
  Over.homMk (ObjectProperty.homMk (reesChartSituation N hN P).relativeProjToBase)
    (ObjectProperty.hom_ext _ rfl)

/-- The structure morphism `P_R ⟶ R`. -/
def reesProjRelationHom : reesProjRelation N hN P hcR ⟶ P.R :=
  Over.homMk (ObjectProperty.homMk (reesRelationSituation N hN P).relativeProjToBase)
    (ObjectProperty.hom_ext _ rfl)

/-- A morphism `P_R ⟶ P_U` over a map `R ⟶ U` is a morphism over `S`. -/
theorem reesSituationBaseChange_comp_structureMap {g : P.R ⟶ P.U}
    [AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map g)]
    (h : (reesChartIdeal N hN P).comap ((BigFppfOver.toScheme B S hS).map g) =
      reesRelationIdeal N hN P) :
    (ObjectProperty.homMk (DCAG.Blowup.reesSituationBaseChange
          ((BigFppfOver.toScheme B S hS).map g) (reesChartIdeal N hN P) h) :
        (reesProjRelation N hN P hcR).left ⟶ (reesProjChart N hN P hcU).left) ≫
        (reesProjChart N hN P hcU).hom =
      (reesProjRelation N hN P hcR).hom := by
  refine ObjectProperty.hom_ext _ ?_
  change DCAG.Blowup.reesSituationBaseChange _ (reesChartIdeal N hN P) h ≫
      (reesChartSituation N hN P).relativeProjToBase ≫ B.inclusion.map P.U.hom =
    (reesRelationSituation N hN P).relativeProjToBase ≫ B.inclusion.map P.R.hom
  have hw : (BigFppfOver.toScheme B S hS).map g ≫ B.inclusion.map P.U.hom =
      B.inclusion.map P.R.hom :=
    (Functor.map_comp _ _ _).symm.trans (congrArg B.inclusion.map (Over.w g))
  exact ((reassoc_of% (DCAG.Blowup.reesSituationBaseChange_comp_relativeProjToBase _ _ h))
    _).trans (congrArg (_ ≫ ·) hw)

/-- The source projection `P_R ⟶ P_U`, over the source map `R ⟶ U`. -/
def reesProjSource : reesProjRelation N hN P hcR ⟶ reesProjChart N hN P hcU :=
  haveI := flat_toScheme_map_presentation_source P
  Over.homMk (ObjectProperty.homMk (DCAG.Blowup.reesSituationBaseChange
      ((BigFppfOver.toScheme B S hS).map P.source) (reesChartIdeal N hN P)
      (comap_reesChartIdeal_source N hN P)))
    (reesSituationBaseChange_comp_structureMap N hN P hcU hcR (comap_reesChartIdeal_source N hN P))

/-- The target projection `P_R ⟶ P_U`, over the target map `R ⟶ U`. -/
def reesProjTarget : reesProjRelation N hN P hcR ⟶ reesProjChart N hN P hcU :=
  haveI := flat_toScheme_map_presentation_target P
  Over.homMk (ObjectProperty.homMk (DCAG.Blowup.reesSituationBaseChange
      ((BigFppfOver.toScheme B S hS).map P.target) (reesChartIdeal N hN P)
      (comap_reesChartIdeal_target N hN P)))
    (reesSituationBaseChange_comp_structureMap N hN P hcU hcR (comap_reesChartIdeal_target N hN P))

/-- `P_R` is the base change of `P_U` along a flat map `g : R ⟶ U` for which the inverse image of
the ideal sheaf on `U` is that on `R`. -/
private theorem isPullback_reesProj_of_comap {g : P.R ⟶ P.U}
    [AlgebraicGeometry.Flat ((BigFppfOver.toScheme B S hS).map g)]
    (h : (reesChartIdeal N hN P).comap ((BigFppfOver.toScheme B S hS).map g) =
      reesRelationIdeal N hN P) :
    IsPullback
      (Over.homMk (ObjectProperty.homMk (DCAG.Blowup.reesSituationBaseChange
        ((BigFppfOver.toScheme B S hS).map g) (reesChartIdeal N hN P) h))
        (reesSituationBaseChange_comp_structureMap N hN P hcU hcR h) :
        reesProjRelation N hN P hcR ⟶ reesProjChart N hN P hcU)
      (reesProjRelationHom N hN P hcR) (reesProjChartHom N hN P hcU) g :=
  IsPullback.of_map_of_faithful (BigFppfOver.toScheme B S hS)
    (DCAG.Blowup.isPullback_reesSituationBaseChange _ _ h)

/-- `P_R` is the base change of `P_U` along the source map. -/
theorem isPullback_reesProjSource :
    IsPullback (reesProjSource N hN P hcU hcR) (reesProjRelationHom N hN P hcR)
      (reesProjChartHom N hN P hcU) P.source :=
  have := flat_toScheme_map_presentation_source P
  isPullback_reesProj_of_comap N hN P hcU hcR (comap_reesChartIdeal_source N hN P)

/-- `P_R` is the base change of `P_U` along the target map. -/
theorem isPullback_reesProjTarget :
    IsPullback (reesProjTarget N hN P hcU hcR) (reesProjRelationHom N hN P hcR)
      (reesProjChartHom N hN P hcU) P.target :=
  have := flat_toScheme_map_presentation_target P
  isPullback_reesProj_of_comap N hN P hcU hcR (comap_reesChartIdeal_target N hN P)

/-! ### The glueing datum and the blowup -/

/-- The glueing datum of the relative `Proj` of the Rees algebra of a quasi-coherent ideal sheaf on
`X`, if `P_R ⇉ P_U` is an equivalence relation. -/
def reesGlueingData
    (heq : CategoryTheory.IsEquivalenceRelation
      ((Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR))
      ((Over.post B.inclusion).map (reesProjSource N hN P hcU hcR))) :
    RelativeProjGlueingData B S hS X.obj X.property where
  presentation := P
  chartSituation := reesChartSituation N hN P
  relationSituation := reesRelationSituation N hN P
  chartBaseIso := Iso.refl _
  relationBaseIso := Iso.refl _
  projChart := reesProjChart N hN P hcU
  projChartIso := Iso.refl _
  projChartHom := reesProjChartHom N hN P hcU
  projChartHom_comp := (Category.comp_id _).trans (Category.id_comp _).symm
  projRelation := reesProjRelation N hN P hcR
  projRelationIso := Iso.refl _
  projRelationHom := reesProjRelationHom N hN P hcR
  projRelationHom_comp := (Category.comp_id _).trans (Category.id_comp _).symm
  projTarget := reesProjTarget N hN P hcU hcR
  projSource := reesProjSource N hN P hcU hcR
  isPullback_projTarget := isPullback_reesProjTarget N hN P hcU hcR
  isPullback_projSource := isPullback_reesProjSource N hN P hcU hcR
  projIsEquivalenceRelation := heq

/-- The blowup of `X` given by a quasi-coherent ideal sheaf: the relative `Proj` of its Rees
algebra. -/
def blowUp
    (heq : CategoryTheory.IsEquivalenceRelation
      ((Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR))
      ((Over.post B.inclusion).map (reesProjSource N hN P hcU hcR))) :
    (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  (reesGlueingData N hN P hcU hcR heq).relativeProj

/-- The blowup is an algebraic space. -/
theorem isAlgebraicSpace_blowUp
    (heq : CategoryTheory.IsEquivalenceRelation
      ((Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR))
      ((Over.post B.inclusion).map (reesProjSource N hN P hcU hcR))) :
    IsAlgebraicSpace B S hS (blowUp N hN P hcU hcR heq) :=
  (reesGlueingData N hN P hcU hcR heq).isAlgebraicSpace_relativeProj

/-- The morphism from the blowup to `X`. -/
def blowUpToBase
    (heq : CategoryTheory.IsEquivalenceRelation
      ((Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR))
      ((Over.post B.inclusion).map (reesProjSource N hN P hcU hcR))) :
    blowUp N hN P hcU hcR heq ⟶ X.obj :=
  (reesGlueingData N hN P hcU hcR heq).toBase

/-- The blowup, as an algebraic space over `S`. -/
def blowUpSpace
    (heq : CategoryTheory.IsEquivalenceRelation
      ((Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR))
      ((Over.post B.inclusion).map (reesProjSource N hN P hcU hcR))) :
    AlgebraicSpaces B S hS :=
  ⟨blowUp N hN P hcU hcR heq, isAlgebraicSpace_blowUp N hN P hcU hcR heq⟩

/-- The morphism from the blowup to `X`, as a morphism of algebraic spaces. -/
def blowUpHom
    (heq : CategoryTheory.IsEquivalenceRelation
      ((Over.post B.inclusion).map (reesProjTarget N hN P hcU hcR))
      ((Over.post B.inclusion).map (reesProjSource N hN P hcU hcR))) :
    blowUpSpace N hN P hcU hcR heq ⟶ X :=
  ObjectProperty.homMk (blowUpToBase N hN P hcU hcR heq)

/-! ### The blowup along a closed subspace, and its exceptional divisor -/

section Centre

variable (Z : ClosedSubspaces B S hS X.obj) (P : Presentation B S hS X.obj X.property)

/-- The defining ideal sheaf of the closed subspace in which `X` is blown up. -/
abbrev centreIdeal : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule :=
  definingIdealSheaf B S hS X Z

variable
  (hcU : B.Contains (reesChartSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)
  (hcR : B.Contains (reesRelationSituation (centreIdeal Z)
      (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P).relativeProj)
  (heq : CategoryTheory.IsEquivalenceRelation
      ((Over.post B.inclusion).map (reesProjTarget (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR))
      ((Over.post B.inclusion).map (reesProjSource (centreIdeal Z)
        (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR)))

/-- The *blowup* of an algebraic space `X` in a closed subspace `Z`: the relative `Proj` of the Rees
algebra `⨁ₙ 𝓘_Zⁿ`, as an algebraic space over `S`. -/
@[stacks 085Q "the blowup, with the equivalence relation as an argument"]
def blowUpAlong : AlgebraicSpaces B S hS :=
  blowUpSpace (centreIdeal Z) (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR heq

/-- The morphism from the blowup of `X` in `Z` to `X`. -/
@[stacks 085Q "the morphism to `X`, with the equivalence relation as an argument"]
def blowUpAlongHom : blowUpAlong Z P hcU hcR heq ⟶ X :=
  blowUpHom (centreIdeal Z) (definingIdealSheaf_isCartesianOnAffineCharts _ _ _ _ Z) P hcU hcR heq

/-- The *exceptional divisor* of the blowup of `X` in `Z`: the inverse image of `Z`. -/
@[stacks 085Q "the exceptional divisor, with the equivalence relation as an argument"]
def exceptionalDivisor : ClosedSubspaces B S hS (blowUpAlong Z P hcU hcR heq).obj :=
  preimageClosedSubspace (blowUpAlongHom Z P hcU hcR heq) Z

end Centre

end AlgebraicGeometry.Space

end
