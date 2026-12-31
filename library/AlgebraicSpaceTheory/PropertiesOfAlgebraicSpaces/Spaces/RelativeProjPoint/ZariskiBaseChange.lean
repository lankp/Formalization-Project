/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/ZariskiBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.Algebra
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.ModulesOnSites.Sheaf.PullbackCompMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.SheavesOnSpaces.SymmetricPullback.Transpose
public import Preliminaries.SitesAndSheaves.RightAdjointSections
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.BaseChange
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Quadruple
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# Sections of a direct image along a morphism of test objects, on Zariski opens

Let `τ : T' ⟶ T` be a morphism of the big fppf category over `S` and let `φ` be the morphism of
represented algebraic spaces it induces. For a Zariski open `O` of the scheme underlying `T` the
base change along `φ` of the étale chart cut out by `O` is the étale chart cut out by the preimage
open `τ⁻¹(O)`.

## Main definitions

* `AlgebraicGeometry.Space.baseChangeSelfOpensIso`: the base change along `φ` of the chart of `O` is
  the chart of `τ⁻¹(O)`.
* `AlgebraicGeometry.Space.directImageSelfOpensSection`: the identification
  `(φ_* F)(O) ⟶ F(τ⁻¹(O))`.

## Main results

* `AlgebraicGeometry.Space.directImageSelfOpensSection_map`: it is natural in the sheaf.
* `AlgebraicGeometry.Space.subsingleton_inverseImage_selfOpens`: the sheaf corepresenting the
  sections over `O` of a direct image has at most one section anywhere, so any two natural maps out
  of those sections agree (`DCAG.Sites.SheafSection.natural_family_ext`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (yonedaSpace)
open DCAG.Sites.SheafSection
open scoped DCAG.Sites.SheafSection.OfEssentiallySmall

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The preimage of a Zariski open of the scheme underlying `T` along the scheme morphism of
`τ : T' ⟶ T`. -/
abbrev preimageOpens {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (O : (chartScheme (idEtaleChart B S hS T)).Opens) :
    (chartScheme (idEtaleChart B S hS T')).Opens :=
  ((BigFppfOver.toScheme B S hS).map τ) ⁻¹ᵁ O

/-- The base change of the chart of a Zariski open is the chart of the preimage open. -/
def baseChangeSelfOpensIso {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (O : (chartScheme (idEtaleChart B S hS T)).Opens) :
    (smallBaseChange B S hS (representedSpaceMap B S hS τ)
        (relativelyRepresentable_yoneda_map B S hS τ)).obj
        ((selfOpensFunctor B S hS T).obj O) ≅
      (selfOpensFunctor B S hS T').obj (preimageOpens τ O) :=
  (representedSmallEtaleEquivalence B S hS T').unitIso.app _ ≪≫
    (representedSmallEtaleEquivalence B S hS T').inverse.mapIso
      ((representedSmallEtaleBaseChangeIso B S hS τ
          (relativelyRepresentable_yoneda_map B S hS τ)).app _ ≪≫
        (smallEtaleBaseChange (associatedBigEtaleSite B) τ.left).mapIso
          ((representedSmallEtaleEquivalence B S hS T).counitIso.app _) ≪≫
        (SmallEtale.baseChangeOpensObjIso (associatedBigEtaleSite B) τ.left O).symm)

/-- The morphism of small étale ringed topoi of a morphism of test objects. -/
abbrev testToposHom {T T' : BigFppfOver B S hS} (τ : T' ⟶ T) :=
  smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS τ)

/-- Sections over a Zariski open of a direct image along a morphism of test objects. The sections
over `O` of `φ_* F` are the sections of `F` over the base change of the chart of `O`, which is the
chart of `τ⁻¹(O)`. -/
def directImageSelfOpensSection {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (O : (chartScheme (idEtaleChart B S hS T)).Opens)
    (F : Sheaf (SmallEtale.topology B S hS (yoneda.obj T')) (Type u))
    (x : ((testToposHom τ).toToposHom.pushforward.obj F).obj.obj
      (op ((selfOpensFunctor B S hS T).obj O))) :
    F.obj.obj (op ((selfOpensFunctor B S hS T').obj (preimageOpens τ O))) :=
  F.obj.map (baseChangeSelfOpensIso τ O).inv.op
    (((smallEtaleDirectImageRanIso B S hS (representedSpaceMap B S hS τ) ≪≫
      chartRanIso B S hS (representedSpaceMap B S hS τ)
        (relativelyRepresentable_yoneda_map B S hS τ)).hom.app F).hom.app _ x)

/-- The identification of sections is natural in the sheaf. -/
theorem directImageSelfOpensSection_map {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (O : (chartScheme (idEtaleChart B S hS T)).Opens)
    {F F' : Sheaf (SmallEtale.topology B S hS (yoneda.obj T')) (Type u)} (g : F ⟶ F')
    (x : ((testToposHom τ).toToposHom.pushforward.obj F).obj.obj
      (op ((selfOpensFunctor B S hS T).obj O))) :
    directImageSelfOpensSection τ O F'
        (((testToposHom τ).toToposHom.pushforward.map g).hom.app _ x) =
      g.hom.app _ (directImageSelfOpensSection τ O F x) := by
  have h1 := congrArg (fun k ↦ k.hom.app (op ((selfOpensFunctor B S hS T).obj O)) x)
    ((smallEtaleDirectImageRanIso B S hS (representedSpaceMap B S hS τ) ≪≫
      chartRanIso B S hS (representedSpaceMap B S hS τ)
        (relativelyRepresentable_yoneda_map B S hS τ)).hom.naturality g)
  exact (congrArg (F'.obj.map (baseChangeSelfOpensIso τ O).inv.op) h1).trans
    (NatTrans.naturality_apply g.hom _ _).symm

/-- The inverse image, along a morphism to the space of `T`, of the sheafified representable of the
chart of a Zariski open of `T` has at most one section over every chart. -/
theorem subsingleton_inverseImage_selfOpens {T : BigFppfOver B S hS}
    {P : AlgebraicSpaces B S hS} (φ : P ⟶ yonedaSpace B S hS T)
    (O : (chartScheme (idEtaleChart B S hS T)).Opens) (Q : (SmallEtale B S hS P.1)ᵒᵖ) :
    Subsingleton (((smallEtaleRingedToposHom B S hS φ).toToposHom.inverseImage.obj
      ((presheafToSheaf (SmallEtale.topology B S hS (yoneda.obj T)) (Type u)).obj
        (shrinkYoneda.{u}.obj ((selfOpensFunctor B S hS T).obj O)))).obj.obj Q) := by
  have := (smallEtaleRingedToposHom B S hS φ).toToposHom.preservesFiniteLimits
  exact subsingleton_obj_of_subsingleton_hom
    (L := (smallEtaleRingedToposHom B S hS φ).toToposHom.inverseImage)
    (op ((selfOpensFunctor B S hS T).obj O))
    (fun W ↦ subsingleton_hom_selfOpensFunctor B S hS T W O) Q

/-- The identification of sections, as a natural transformation of section functors. -/
def directImageSelfOpensNatTrans {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (O : (chartScheme (idEtaleChart B S hS T)).Opens) :
    (testToposHom τ).toToposHom.pushforward ⋙
        Sheaf.sectionsFunctor (SmallEtale.topology B S hS (yoneda.obj T))
          (op ((selfOpensFunctor B S hS T).obj O)) ⟶
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS (yoneda.obj T'))
        (op ((selfOpensFunctor B S hS T').obj (preimageOpens τ O))) where
  app F := TypeCat.ofHom (directImageSelfOpensSection τ O F)
  naturality _ _ g := by
    ext x
    exact directImageSelfOpensSection_map τ O g x

/-- The structure map of the chart of a Zariski open, on sections: a function on the open, read as a
global function on the open subscheme and transported to the chart. -/
theorem selfOpensStructureMap_hom_app (T : BigFppfOver B S hS)
    (O : (chartScheme (idEtaleChart B S hS T)).Opens)
    (r : Γ((BigFppfOver.toScheme B S hS).obj T, O)) :
    (selfOpensStructureMap B S hS T).hom.app (op O) r =
      (representedSchemeStructureSheaf B S hS T).obj.map
        ((representedSmallEtaleEquivalence B S hS T).counit.app
          (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj T) T.left.property O)).op
        ((forget₂ CommRingCat RingCat).map (Scheme.Opens.topIso O).inv r) :=
  rfl

/-- The counit at a Zariski open `W` of the scheme of `T`, followed by the inclusion of `W`, is the
structure morphism of the chart of `W`. -/
theorem counit_opensObj_comp_ι (T : BigFppfOver B S hS)
    (W : ((BigFppfOver.toScheme B S hS).obj T).Opens) :
    (associatedBigEtaleSite B).inclusion.map
        ((representedSmallEtaleEquivalence B S hS T).counit.app
          (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj T) T.left.property W)).hom.left ≫ W.ι =
      (BigFppfOver.toScheme B S hS).map
        (yonedaEquiv ((selfOpensFunctor B S hS T).obj W).1.hom) :=
  ((associatedBigEtaleSite B).inclusion.map_comp _ _).symm.trans
    (congrArg (associatedBigEtaleSite B).inclusion.map
      (Over.w ((representedSmallEtaleEquivalence B S hS T).counit.app
        (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj T) T.left.property W)).hom))

/-- The chart of `τ⁻¹(O)`, identified with the base change of the chart of `O`, projects to the
chart of `O` over `τ`. -/
theorem baseChangeSelfOpensIso_inv_snd_comp {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (O : ((BigFppfOver.toScheme B S hS).obj T).Opens) :
    (baseChangeSelfOpensIso τ O).inv.hom.left ≫
        (relativelyRepresentable_yoneda_map B S hS τ).snd
          ((selfOpensFunctor B S hS T).obj O).1.hom ≫
        yonedaEquiv ((selfOpensFunctor B S hS T).obj O).1.hom =
      yonedaEquiv ((selfOpensFunctor B S hS T').obj (preimageOpens τ O)).1.hom ≫ τ := by
  have hsq := congrArg yonedaEquiv
    ((relativelyRepresentable_yoneda_map B S hS τ).w ((selfOpensFunctor B S hS T).obj O).1.hom)
  rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map] at hsq
  have hκ : (baseChangeSelfOpensIso τ O).inv.hom.left ≫
      yonedaEquiv ((relativelyRepresentable_yoneda_map B S hS τ).fst
        ((selfOpensFunctor B S hS T).obj O).1.hom) =
      yonedaEquiv ((selfOpensFunctor B S hS T').obj (preimageOpens τ O)).1.hom :=
    (yonedaEquiv_naturality _ _).trans
      (congrArg yonedaEquiv (CostructuredArrow.w (baseChangeSelfOpensIso τ O).inv.hom))
  exact (congrArg _ hsq.symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ τ) hκ))

/-- The base change of the chart of an open lies, as a morphism of schemes, over the restriction of
`τ` to the open. -/
theorem baseChangeSelfOpensIso_inv_snd_counit {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (O : ((BigFppfOver.toScheme B S hS).obj T).Opens) :
    (BigFppfOver.toScheme B S hS).map (baseChangeSelfOpensIso τ O).inv.hom.left ≫
    (BigFppfOver.toScheme B S hS).map ((relativelyRepresentable_yoneda_map B S hS τ).snd
        ((selfOpensFunctor B S hS T).obj O).1.hom) ≫
      (associatedBigEtaleSite B).inclusion.map
        ((representedSmallEtaleEquivalence B S hS T).counit.app
          (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj T) T.left.property O)).hom.left =
    (associatedBigEtaleSite B).inclusion.map
        ((representedSmallEtaleEquivalence B S hS T').counit.app
          (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj T') T'.left.property
            (preimageOpens τ O))).hom.left ≫
      ((BigFppfOver.toScheme B S hS).map τ).resLE O (preimageOpens τ O) le_rfl := by
  have hι : (((BigFppfOver.toScheme B S hS).map τ).resLE O (preimageOpens τ O) le_rfl) ≫ O.ι =
      (preimageOpens τ O).ι ≫ (BigFppfOver.toScheme B S hS).map τ := Scheme.Hom.resLE_comp_ι _ _
  refine (cancel_mono O.ι).1 ?_
  rw [Category.assoc, Category.assoc]
  refine Eq.trans (congrArg _ (congrArg _ (counit_opensObj_comp_ι T O)))
    (Eq.trans ?_ ((congrArg _ hι).symm.trans (Category.assoc _ _ _).symm))
  refine Eq.trans ?_ ((congrArg (· ≫ (BigFppfOver.toScheme B S hS).map τ)
    (counit_opensObj_comp_ι T' (preimageOpens τ O))).symm.trans (Category.assoc _ _ _))
  exact (congrArg _ (Functor.map_comp _ _ _).symm).trans ((Functor.map_comp _ _ _).symm.trans
    ((congrArg _ (baseChangeSelfOpensIso_inv_snd_comp τ O)).trans (Functor.map_comp _ _ _)))

/-- A function on a Zariski open `O` of `T`, read on the chart of `O` and pulled back to the chart
of `τ⁻¹(O)`, is its pullback along `τ`, read on that chart. -/
theorem appTop_baseChangeSelfOpensIso_inv {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (O : ((BigFppfOver.toScheme B S hS).obj T).Opens)
    (r : Γ((BigFppfOver.toScheme B S hS).obj T, O)) :
    Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
        (baseChangeSelfOpensIso τ O).inv.hom.left).op
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_yoneda_map B S hS τ).snd
          ((selfOpensFunctor B S hS T).obj O).1.hom)).op
        (Scheme.Γ.map ((associatedBigEtaleSite B).inclusion.map
          ((representedSmallEtaleEquivalence B S hS T).counit.app
            (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
              ((BigFppfOver.toScheme B S hS).obj T) T.left.property O)).hom.left).op
          ((Scheme.Opens.topIso O).inv r))) =
    Scheme.Γ.map ((associatedBigEtaleSite B).inclusion.map
          ((representedSmallEtaleEquivalence B S hS T').counit.app
            (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
              ((BigFppfOver.toScheme B S hS).obj T') T'.left.property
              (preimageOpens τ O))).hom.left).op
      ((Scheme.Opens.topIso (preimageOpens τ O)).inv
        (((BigFppfOver.toScheme B S hS).map τ).app O r)) := by
  have hr := congrArg (fun g ↦ g.appTop ((Scheme.Opens.topIso O).inv r))
    (baseChangeSelfOpensIso_inv_snd_counit τ O)
  simp only [Scheme.Hom.comp_appTop] at hr
  have hl := congrArg (fun g ↦ (ConcreteCategory.hom g) r)
    (Scheme.Opens.topIso_inv_appTop_of_comp ((BigFppfOver.toScheme B S hS).map τ) O
      (((BigFppfOver.toScheme B S hS).map τ).resLE O (preimageOpens τ O) le_rfl)
      (Scheme.Hom.resLE_comp_ι _ _))
  simp only [CommRingCat.comp_apply] at hl
  exact hr.trans (congrArg (ConcreteCategory.hom (Scheme.Hom.appTop
    ((associatedBigEtaleSite B).inclusion.map
      ((representedSmallEtaleEquivalence B S hS T').counit.app
        (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T') T'.left.property
        (preimageOpens τ O))).hom.left))) hl)

/-- For a morphism `τ : T' ⟶ T` of the site, the structure map `𝒪 ⟶ τ_*𝒪` of the represented
algebraic spaces sends the section given by a function `r` on an open `O` of the scheme `T` to the
one given by the pullback of `r` along `τ`. -/
theorem directImageSelfOpensSection_structureSharp {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)
    (O : (chartScheme (idEtaleChart B S hS T)).Opens)
    (r : Γ((BigFppfOver.toScheme B S hS).obj T, O)) :
    directImageSelfOpensSection τ O
        (Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedTopos B S hS (yonedaSpace B S hS T')).O))
        ((structureSharp B S hS (representedSpaceMap B S hS τ)).hom.app _
          ((selfOpensStructureMap B S hS T).hom.app (op O) r)) =
      (selfOpensStructureMap B S hS T').hom.app (op (preimageOpens τ O))
        (((BigFppfOver.toScheme B S hS).map τ).app O r) := by
  have h := congrArg (fun k ↦ (k.hom.app (op ((selfOpensFunctor B S hS T).obj O)))
      ((selfOpensStructureMap B S hS T).hom.app (op O) r))
    (structureSharp_comp_chartRanIso B S hS (representedSpaceMap B S hS τ)
      (relativelyRepresentable_yoneda_map B S hS τ))
  change _ = (ConcreteCategory.hom ((smallBaseChangeSharp B S hS (representedSpaceMap B S hS τ)
      (relativelyRepresentable_yoneda_map B S hS τ)).hom.app _)) _ at h
  exact (congrArg ((Sheaf.ringSheaf (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedTopos B S hS (yonedaSpace B S hS T')).O)).obj.map
        (baseChangeSelfOpensIso τ O).inv.op) h).trans (appTop_baseChangeSelfOpensIso_inv τ O r)

/-- A natural transformation to a sections functor carries the transported scalar action to the
scalar action on sections. -/
theorem _root_.CategoryTheory.Sheaf.natTrans_moduleSMulObj {C : Type*} [Category C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget RingCat.{u})]
    [J.HasSheafCompose (forget AddCommGrpCat.{u})] (R : Sheaf J RingCat.{u})
    (M : SheafOfModules.{u} R) {P : Sheaf J (Type u) ⥤ Type u} [Limits.PreservesFiniteProducts P]
    {X : Cᵒᵖ} (θ : P ⟶ Sheaf.sectionsFunctor J X) (a : P.obj (Sheaf.ringSheaf R))
    (x : P.obj (Sheaf.moduleSheaf R M)) (b : R.obj.obj X) (hab : θ.app _ a = b) :
    θ.app _ (Sheaf.moduleSMulObj R M P a x) =
      (b • (show M.val.obj X from θ.app _ x) : M.val.obj X) := by
  rw [Sheaf.moduleSMulObj_naturality, hab]
  exact Sheaf.sectionsFunctor_map_moduleSMulHom _ _ _ _ _

end AlgebraicGeometry.Space
