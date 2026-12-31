/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GenericRationalFunctions
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.IntegralClosedImage
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ProperPullbackSquare
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ResidueFieldLimit
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSchemeTheoreticSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSubmoduleColimitNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleFlatBaseChangeQuasicoherent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DominantGenericPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.JacobsonFiniteTypePoints
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.CanonicalSectionRegular
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSum
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FinitePresentationChartSections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealFiniteType
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedGlobalSections
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ClosedSubschemeOfIdeal
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ModuleMapChartwiseVanishing
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ModificationsHenselianLocalRing
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ModulesOnSpaces
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartMapVanishingOffSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationArrowIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Normal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SpaceRationalFunctionChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartIdealSupportUnitLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ForkOfTypes
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealSupportIrreducible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Presentation.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedInvertibleTrivial
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedModules
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.AffineSpaceSiteObject
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import Preliminaries.CohomologyOnSites.Torsors.PicardGroupOfARingedSite
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Localization.LocalizedModuleTwoStep
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.ModulesOnSites.Sheaf.StalkLinearEquiv
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.Topology.Noetherian.GenericPointsDenseOpen
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.Divisors.ExceptionalChart
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import SchemeTheory.MoreOnMorphisms.Topologies.Etale.FiniteFreeDominationAffine
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.ProperComplementExtension
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.Schemes.PullbackSections.Stalk
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleAffineBaseChange
public import SchemeTheory.TopologiesOnSchemes.Ph.ProperImmersion
public import SchemeTheory.Varieties.CurveLocalRing.Basic
import AlgebraicSpaceTheory.AlgebraicSpaces.Quot.PicardDescent.BaseChange
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentFinitePresentation
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationModuleColimitTheorem
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Quot.CoherentStackStageSystem
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.GenericPointChart
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Maps
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.BaseChange
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.OpenExtension

/-!
# Extension of coherent modules from the generic fibre

Let `f : P ⟶ W` be a proper morphism to an integral Noetherian algebraic space with generic point
`η`.  Every coherent module on the fibre of `f` over `η` is the restriction of a coherent module on
`P`.  The proof uses AxiomMath's
`Space.exists_iso_modulePullback` ([Stacks, Tag 07V7]).

## Main results

* `DCAG.AlgebraicSpace.exists_iso_hom_comp_eq_of_mono`: two monomorphisms from spectra of
  fields representing the same point are isomorphic.
* `DCAG.AlgebraicSpace.exists_isCoherent_nonempty_modulePullback_iso`: every coherent module
  on the fibre over the generic point is the inverse image of a coherent module.

## References

* [Lan26m], proof of Lemma 3.10 (`lem:triangulated-generic-pushforward`)
* [Stacks] The Stacks Project, Tag 07V7.

## Tags

coherent module, generic fibre, limit of algebraic spaces
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Two monomorphisms from spectra of fields to an algebraic space which represent the same point
are isomorphic over the space. -/
theorem exists_iso_hom_comp_eq_of_mono {X : AlgebraicSpaces B S hS} (r : Representative X)
    [Mono r.hom.hom] {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S}
    (t : fieldSpace hS hk σ ⟶ X) [Mono t.hom] (h : (ofHom t).point = r.point) :
    ∃ e : r.space ≅ fieldSpace hS hk σ, e.hom ≫ t = r.hom := by
  have h₁ : Mono (yonedaEquiv.symm (ofHom t).value) := by
    change Mono (yonedaEquiv.symm (yonedaEquiv t.hom))
    rwa [Equiv.symm_apply_apply]
  have h₂ : Mono (yonedaEquiv.symm r.value) := ‹Mono r.hom.hom›
  obtain ⟨e, he⟩ := iso_of_mono_of_point_eq B S hS X.1 X.2 r (ofHom t) h.symm
  refine ⟨ObjectProperty.isoMk _ (yoneda.mapIso e), ObjectProperty.hom_ext _
    (yonedaEquiv.injective ?_)⟩
  rw [Representative.hom_hom, Equiv.apply_symm_apply, ← he]
  exact (yonedaEquiv_naturality t.hom e.hom).symm

section Stage

variable {T : BigFppfOver B S hS} (t : (BigFppfOver.toScheme B S hS).obj T)

/-- The affine open neighbourhoods of a point of a scheme, as affine objects of the site. -/
private noncomputable abbrev affineNhds :
    AffineOpenNhds ((BigFppfOver.toScheme B S hS).obj T) t ⥤ BigAffineFppf B S hS :=
  ObjectProperty.lift _ (affineNhdsSystem B S hS T t) fun V ↦ V.property

/-- The spectrum of the residue field of a point as a cone over its affine open neighbourhoods. -/
private noncomputable def affineResidueCone : Cone (affineNhds (hS := hS) t) where
  pt := ⟨(residueCone B S hS T t).pt, inferInstanceAs (IsAffine (Spec _))⟩
  π :=
    { app V := ObjectProperty.homMk ((residueCone B S hS T t).π.app V)
      naturality _ _ m := ObjectProperty.hom_ext _ ((residueCone B S hS T t).π.naturality m) }

variable {t}

/-- The preimage of a smaller neighbourhood of `t` in an open subscheme of the target is an open
subspace of the source. -/
private lemma isOpenImmersion_baseChangeProjection_stageTestSystem (D : CoherentSituation B S hS)
    {j : AlgebraicGeometry.yonedaSpace B S hS T ⟶ D.Y} (hj : IsOpenImmersion B S hS j.hom)
    (V : AffineOpenNhds ((BigFppfOver.toScheme B S hS).obj T) t) (k) :
    IsOpenImmersion B S hS (baseChangeProjection D.f ((D.stageTestSystem (affineNhds (hS := hS) t)
      ((schemeSpaceFunctor B S hS).map (openSiteObjectHom B S hS T V.obj.1) ≫ j :
        (schemeSpaceFunctor B S hS).obj ((BigAffineFppf.inclusion B S hS).obj
          ((affineNhds (hS := hS) t).obj V)) ⟶ D.Y)).obj k)).hom := by
  have h₁ : IsOpenImmersion B S hS (yoneda.map (openSiteObjectHom B S hS T V.obj.1)) :=
    isOpenImmersion_yoneda_map B S hS _
      (inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (Scheme.Opens.ι V.obj.1)))
  have h₂ : IsOpenImmersion B S hS (yoneda.map ((affineNhdsSystem B S hS T t).map k.hom)) :=
    isOpenImmersion_yoneda_map B S hS _ (inferInstanceAs (AlgebraicGeometry.IsOpenImmersion
      (Scheme.homOfLE _ (leOfHom ((affineOpenNhds _ t).ι.map k.hom)))))
  exact isOpenImmersion_of_isPullback B S hS (isPullback_baseChangeSpace D.f _).flip
    (isOpenImmersion_comp B S hS _ _ h₂ (isOpenImmersion_comp B S hS _ _ h₁ hj))

/-- Let `T` be an open subscheme of the target of a morphism `X ⟶ Y` of finite presentation, `X`
Noetherian, and `t` a point of `T` whose local ring is a field.  Every coherent module on the fibre
of `X` over `t` is the inverse image of a coherent module on `X`. -/
private theorem exists_isCoherent_nonempty_modulePullback_sourceProjection_iso
    (D : CoherentSituation B S hS) (hX : IsNoetherianSpace D.X) (ht : IsField
      (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk t))
    {j : AlgebraicGeometry.yonedaSpace B S hS T ⟶ D.Y} (hj : IsOpenImmersion B S hS j.hom)
    (V : AffineOpenNhds ((BigFppfOver.toScheme B S hS).obj T) t) {A : SchemesOver D.Y}
    (hA : A = CostructuredArrow.mk ((schemeSpaceFunctor B S hS).map
      (residueToAffineNhds B S hS T t V) ≫ (schemeSpaceFunctor B S hS).map
        (openSiteObjectHom B S hS T V.obj.1) ≫ j))
    (hN : IsNoetherianSpace (D.space A))
    {F : Space.Modules.{u, u} B S hS (D.space A).1 (D.space A).2}
    (hF : IsCoherent B S hS (D.space A).1 (D.space A).2 F) :
    ∃ G : Space.Modules.{u, u} B S hS D.X.1 D.X.2, IsCoherent B S hS D.X.1 D.X.2 G ∧
      Nonempty ((modulePullback B S hS (baseChangeProjection D.f A)).obj G ≅ F) := by
  subst hA
  let E := affineNhds (hS := hS) t
  let c := affineResidueCone (hS := hS) t
  let g : (schemeSpaceFunctor B S hS).obj ((BigAffineFppf.inclusion B S hS).obj (E.obj V)) ⟶ D.Y :=
    (schemeSpaceFunctor B S hS).map (openSiteObjectHom B S hS T V.obj.1) ≫ j
  have hc : IsLimit ((BigAffineFppf.toScheme B S hS).mapCone c) :=
    isLimitToSchemeResidueCone B S hS T t ht
  have : Fact _ := ⟨hN.2.2⟩
  obtain ⟨k, Q, hQ, ⟨e⟩⟩ := exists_iso_modulePullback
    (D := D.stageTestSystem E g ⋙ baseChangeOver D.f ⋙ Over.forget D.X)
    (c := (baseChangeOver D.f ⋙ Over.forget D.X).mapCone (D.stageTestCone E c g))
    (D.isAffineHom_stageSpaceSystem_map E g) (D.isLimitStageSpaceCone E c g hc)
    (D.siteContainsBaseChangeLimits_stageSpaceSystem E c g hc)
    (D.isQuasiCompactSpace_stageSpaceSystem E g)
    (D.isAbsolutelyQuasiSeparated_stageSpaceSystem E g) F
    ((isCoherent_iff_isFinitePresentationOnSite B S hS _ _ F).1 hF)
  have hk := isOpenImmersion_baseChangeProjection_stageTestSystem D hj V k
  have hk' := isEtale_of_isOpenImmersion B S hS hk
  have : Fact (HasEtaleLocalProperty B S hS
      ((D.stageTestSystem E g ⋙ baseChangeOver D.f ⋙ Over.forget D.X).obj k).1
      fun V ↦ IsLocallyNoetherian V) :=
    ⟨hasEtaleLocalProperty_of_isEtale B S hS (D.space ((D.stageTestSystem E g).obj k)).2 D.X.2 hk'
      hX.2.2⟩
  obtain ⟨G, hG, ⟨e'⟩⟩ := exists_isCoherent_nonempty_etaleModulePullback_iso hX _ hk
    ((isCoherent_iff_isFinitePresentationOnSite B S hS _ _ Q).2 hQ)
  refine ⟨G, hG, ⟨(eqToIso (congrArg (modulePullback B S hS)
    (baseChangeMap_comp_projection D.f ((D.stageTestCone E c g).π.app k)))).symm.app G ≪≫
      (modulePullbackCompIso B S hS _ _).symm.app G ≪≫
      (modulePullback B S hS (D.relativeMap ((D.stageTestCone E c g).π.app k))).mapIso
        ((modulePullbackIsoEtaleModulePullback B S hS _ hk').app G ≪≫ e') ≪≫ e.symm⟩⟩

end Stage

variable {W P Q : AlgebraicSpaces B S hS}

/-- Let `T` be an open subscheme of an integral Noetherian algebraic space `W` and `r` a
monomorphism representing the generic point of `W`.  Over `W`, the source of `r` is isomorphic to
the spectrum of the residue field of `T` at its generic point. -/
private theorem exists_iso_residueToAffineNhds_comp_eq (hW : IsNoetherianSpace W)
    (hWi : IsIntegralSpace B S hS W.1) {η : Pts W} (hη : IsGenericPoint η Set.univ)
    {r : Representative W} (hr : r.Represents η) [Mono r.hom.hom] {T : BigFppfOver B S hS}
    [IsIntegral ((BigFppfOver.toScheme B S hS).obj T)]
    {j : AlgebraicGeometry.yonedaSpace B S hS T ⟶ W} (hj : IsOpenImmersion B S hS j.hom)
    (V : AffineOpenNhds ((BigFppfOver.toScheme B S hS).obj T)
      (genericPoint ((BigFppfOver.toScheme B S hS).obj T))) :
    ∃ e : r.space ≅ (schemeSpaceFunctor B S hS).obj
        ((schemePointRepresentative B S hS T _).siteObject B S hS (yoneda.obj T)),
      e.hom ≫ (schemeSpaceFunctor B S hS).map (residueToAffineNhds B S hS T _ V) ≫
        (schemeSpaceFunctor B S hS).map (openSiteObjectHom B S hS T V.obj.1) ≫ j = r.hom := by
  let t := genericPoint ((BigFppfOver.toScheme B S hS).obj T)
  let z : Representative (AlgebraicGeometry.yonedaSpace B S hS T) :=
    schemePointRepresentative B S hS T t
  have hz : z.hom ≫ j = (schemeSpaceFunctor B S hS).map (residueToAffineNhds B S hS T t V) ≫
      (schemeSpaceFunctor B S hS).map (openSiteObjectHom B S hS T V.obj.1) ≫ j := by
    have h : residueToAffineNhds B S hS T t V ≫ openSiteObjectHom B S hS T V.obj.1 =
        (schemePointRepresentative B S hS T t).siteHom :=
      BigFppfOver.map_toScheme_injective B S hS ((Functor.map_comp _ _ _).trans
        ((residueFieldToOpen_ι B S hS T t V).trans
          (toScheme_map_siteHom_schemePointRepresentative B S hS T t).symm))
    exact (congrArg ((schemeSpaceFunctor B S hS).map · ≫ j) h).symm.trans
      ((congrArg (· ≫ j) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _))
  have h₁ : (ofHom (z.hom ≫ j)).point = r.point := by
    obtain ⟨p, hp, hpη⟩ := chartPoint_genericPoint hW hWi hη hj
    refine (Openness.point_ofHom_comp z j).trans (.trans ?_ (hpη.trans hr.symm))
    exact congrArg (ptsMap j) ((congrArg (fun x ↦ FieldValuedPoint.class B S hS (yoneda.obj T)
      (schemePointRepresentative B S hS T x)) hp.symm).trans
        (schemePointRepresentative_class B S hS T p))
  have h₂ : Mono (z.hom ≫ j).hom := by
    have := mono_fieldMorphism_schemePointRepresentative B S hS T t
    have := mono_of_isOpenImmersion B S hS j.hom hj
    exact mono_comp (fieldMorphism B S hS (yoneda.obj T) z) j.hom
  obtain ⟨e, he⟩ :=
    exists_iso_hom_comp_eq_of_mono (hk := z.contained) (σ := z.toBase) r (z.hom ≫ j) h₁
  exact ⟨e, hz ▸ he⟩

/-- If `φ` is a section of `ψ` and `a = φ ≫ p`, then an isomorphism of `p^*G` with `ψ^*F` gives one
of `a^*G` with `F`. -/
private lemma nonempty_modulePullback_iso_of_comp_eq_id {P Q R : AlgebraicSpaces B S hS} {a : Q ⟶ P}
    {p : R ⟶ P} {φ : Q ⟶ R} {ψ : R ⟶ Q} (h : φ ≫ p = a) (h' : φ ≫ ψ = 𝟙 Q)
    {G : Space.Modules.{u, u} B S hS P.1 P.2} {F : Space.Modules.{u, u} B S hS Q.1 Q.2}
    (e : (modulePullback B S hS p).obj G ≅ (modulePullback B S hS ψ).obj F) :
    Nonempty ((modulePullback B S hS a).obj G ≅ F) :=
  ⟨(eqToIso (congrArg (modulePullback B S hS) h)).symm.app G ≪≫
    (modulePullbackCompIso B S hS _ _).symm.app G ≪≫ (modulePullback B S hS φ).mapIso e ≪≫
    (modulePullbackCompIso B S hS _ _).app F ≪≫
    (eqToIso (congrArg (modulePullback B S hS) h')).app F ≪≫ (modulePullbackIdIso B S hS Q).app F⟩

/-- Let `f : P ⟶ W` be a proper morphism to an integral Noetherian algebraic space and `Q` its fibre
over a monomorphism `r` representing the generic point of `W`.  Every coherent module on `Q` is the
inverse image of a coherent module on `P`. -/
theorem exists_isCoherent_nonempty_modulePullback_iso (hW : IsNoetherianSpace W)
    (hWi : IsIntegralSpace B S hS W.1) {η : Pts W} (hη : IsGenericPoint η Set.univ)
    {r : Representative W} (hr : r.Represents η) [Mono r.hom.hom] {f : P ⟶ W} (hf : IsProperHom f)
    {a : Q ⟶ P} {b : Q ⟶ r.space} (sq : IsPullback a b f r.hom)
    {F : Space.Modules.{u, u} B S hS Q.1 Q.2} (hF : IsCoherent B S hS Q.1 Q.2 F) :
    ∃ G : Space.Modules.{u, u} B S hS P.1 P.2, IsCoherent B S hS P.1 P.2 G ∧
      Nonempty ((modulePullback B S hS a).obj G ≅ F) := by
  obtain ⟨T, j, _, hj, hηj, -⟩ :=
    exists_isAffine_isOpenImmersion_mem_range hW hη isOpen_univ (Set.mem_univ η)
  have := isIntegral_of_isOpenImmersion_of_mem_range hWi hj hηj
  let t := genericPoint ((BigFppfOver.toScheme B S hS).obj T)
  have ht : IsField (((BigFppfOver.toScheme B S hS).obj T).presheaf.stalk t) :=
    Field.toIsField ((BigFppfOver.toScheme B S hS).obj T).functionField
  let D : CoherentSituation B S hS := ⟨P, W, f, isFinitePresentation_of_isFiniteType B S hS P.2 W.2
    f.hom hW.2.2 hf.2.1 (IntegralTransform.isQuasiSeparated_of_isProper hf)⟩
  let V : AffineOpenNhds ((BigFppfOver.toScheme B S hS).obj T) t := Classical.arbitrary _
  let A : SchemesOver W := CostructuredArrow.mk ((schemeSpaceFunctor B S hS).map
    (residueToAffineNhds B S hS T t V) ≫ (schemeSpaceFunctor B S hS).map
      (openSiteObjectHom B S hS T V.obj.1) ≫ j)
  obtain ⟨e, he⟩ : ∃ e : r.space ≅ (schemeSpaceFunctor B S hS).obj A.left,
      e.hom ≫ A.hom = r.hom := exists_iso_residueToAffineNhds_comp_eq hW hWi hη hr hj V
  have sqA := isPullback_baseChangeSpace D.f A
  let φ : Q ⟶ D.space A := sqA.lift a (b ≫ e.hom) (by rw [Category.assoc, he, sq.w])
  have sqφ : IsPullback φ b (baseChangeInclusion D.f A) e.hom :=
    .of_right (by rwa [he, sqA.lift_fst]) (sqA.lift_snd _ _ _) sqA
  have : IsIso φ := sqφ.isIso_fst_of_isIso
  let ψ := inv φ
  have sqψ : IsPullback ψ (ψ ≫ b) b (𝟙 _) := .of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  have hN : IsNoetherianSpace (D.space A) := isNoetherianSpace_of_isProperHom_fieldSpace
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback (sqψ.paste_horiz sq) hf)
  have : Fact _ := ⟨hN.2.2⟩
  obtain ⟨G, hG, ⟨e'⟩⟩ := exists_isCoherent_nonempty_modulePullback_sourceProjection_iso D
    (BaseChange.isNoetherianSpace_of_isProperHom f hW hf) ht hj V (A := A) rfl hN
    (isCoherent_modulePullback B S hS ψ F hF)
  exact ⟨G, hG, nonempty_modulePullback_iso_of_comp_eq_id (sqA.lift_fst _ _ _)
    (IsIso.hom_inv_id φ) e'⟩

end DCAG.AlgebraicSpace
