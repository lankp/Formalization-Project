/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiReadingInvertibleQuotients.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberEffectivity
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberPerMemberIsoDirect
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.PullbackComparison
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.SingleMorphismHomDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.RepresentedZariskiModuleBase
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.AlgebraicSpace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.RestrictionIso
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.ShrinkComparison
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPointSection
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjQuadruplesBaseChangeProj
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportFlatPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeIdEtaleChartTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleModuleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackFlatExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesTensorQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ProjectiveBundle.InvertibleQuotientBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedInvertibleTrivial
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportMonoEpi
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import Preliminaries.ModulesOnSites.ExtendScalarsBaseRing
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPullbackUnital
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushPull
public import Preliminaries.ModulesOnSites.Sheaf.PicardTransport
public import Preliminaries.ModulesOnSites.Sheaf.TwistActionMorphism
public import Preliminaries.MoreOnAlgebra.Ideal.RelationsOfSequence
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualBijective
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.RelativeProjCongrChart
public import SchemeTheory.MoreOnMorphisms.Constructions.ProjAndSpecBaseChange
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymHom
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.GradedSectionsCore
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators

/-!
# Invertible quotients on a represented algebraic space

Let `T` be a scheme of the site.  A quasi-coherent module on the small étale site of `T` restricts
to a quasi-coherent module on the Zariski site of `T`, its Zariski reading, and this is an
equivalence.  It maps invertible quotients to invertible quotients and commutes with base change.

## Main definitions

* `AlgebraicGeometry.Space.zariskiReadingFunctor`: the restriction to the Zariski site.
* `AlgebraicGeometry.Space.zariskiReadingTensorIso`: it commutes with tensor products of
  quasi-coherent modules.
* `AlgebraicGeometry.Space.invertibleQuotientClassZariskiEquiv`: the bijection on isomorphism
  classes of invertible quotients.
* `AlgebraicGeometry.Space.zariskiReadingPullbackIso`: the restriction commutes with pullback.

## Main results

* `AlgebraicGeometry.Space.isInvertible_zariskiReading`: the reading of an invertible module is
  invertible.
* `AlgebraicGeometry.Space.invertibleQuotientClassZariskiEquiv_baseChange`: the bijection commutes
  with base change.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry (yonedaSpace)

universe u

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

/-- Let the counit be an isomorphism at `N`, `L₁` and `L₂`.  An isomorphism `G L₁ ≅ G L₂` under
`G N` comes from an isomorphism `L₁ ≅ L₂` under `N`. -/
private theorem comp_inv_counit_comp_map_comp_counit {N L₁ L₂ : D} (hN : IsIso (adj.counit.app N))
    (h₁ : IsIso (adj.counit.app L₁)) (h₂ : IsIso (adj.counit.app L₂)) (q₁ : N ⟶ L₁)
    (q₂ : N ⟶ L₂) (α : G.obj L₁ ≅ G.obj L₂) (hα : G.map q₁ ≫ α.hom = G.map q₂) :
    q₁ ≫ ((asIso (adj.counit.app L₁)).symm ≪≫ F.mapIso α ≪≫ asIso (adj.counit.app L₂)).hom =
      q₂ := by
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Functor.mapIso_hom, asIso_hom]
  rw [← cancel_epi (adj.counit.app N), ← Category.assoc (adj.counit.app N),
    ← adj.counit_naturality q₁, Category.assoc, IsIso.hom_inv_id_assoc, ← F.map_comp_assoc, hα,
    adj.counit_naturality q₂]

/-- Let the counit be an isomorphism at `N`.  A morphism `G N ⟶ L`, followed by the unit, is the
image of a morphism `N ⟶ F L`. -/
private theorem comp_unit_eq_map_inv_counit_comp {N : D} {L : C} (hN : IsIso (adj.counit.app N))
    (q : G.obj N ⟶ L) :
    q ≫ adj.unit.app L = G.map (inv (adj.counit.app N) ≫ F.map q) := by
  rw [G.map_comp, ← adj.unit_naturality]
  congr 1
  rw [← cancel_mono (G.map (adj.counit.app N)), ← G.map_comp, IsIso.inv_hom_id, G.map_id,
    adj.right_triangle_components]
  rfl

/-- Let the unit be an isomorphism on a class of objects closed under cokernels.  Then `G` maps an
epimorphism between objects at which the counit is an isomorphism to an epimorphism, if the images
lie in the class. -/
private theorem epi_map_of_isIso_counit {C : Type*} [Category C] {D : Type*} [Category D]
    [Abelian C] [Abelian D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (P : ObjectProperty C)
    (hP : ∀ {Y₁ Y₂ : C} (φ : Y₁ ⟶ Y₂), P Y₁ → P Y₂ → P (cokernel φ))
    (hunit : ∀ Y, P Y → IsIso (adj.unit.app Y)) {N₁ N₂ : D} (g : N₁ ⟶ N₂) (hg : Epi g)
    (hε₁ : IsIso (adj.counit.app N₁)) (hε₂ : IsIso (adj.counit.app N₂)) (h₁ : P (R.obj N₁))
    (h₂ : P (R.obj N₂)) : Epi (R.map g) := by
  have := adj.isLeftAdjoint
  have := adj.isRightAdjoint
  have := hunit _ (hP (R.map g) h₁ h₂)
  have hLg : L.map (R.map g) = adj.counit.app N₁ ≫ g ≫ inv (adj.counit.app N₂) := by
    rw [← cancel_mono (adj.counit.app N₂), Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
    exact adj.counit.naturality g
  have : Epi (L.map (R.map g)) := by rw [hLg]; infer_instance
  have hz : IsZero (L.obj (cokernel (R.map g))) :=
    (isZero_cokernel_of_epi (L.map (R.map g))).of_iso (PreservesCokernel.iso L (R.map g))
  exact Preadditive.epi_of_isZero_cokernel _
    ((R.map_isZero hz).of_iso (asIso (adj.unit.app (cokernel (R.map g)))))

section Transpose

variable {ℰ ℰ' 𝒵 𝒵' : Type*} [Category ℰ] [Category ℰ'] [Category 𝒵] [Category 𝒵']
  {φu : ℰ ⥤ ℰ'} {φl : ℰ' ⥤ ℰ} {τu : 𝒵 ⥤ 𝒵'} {τl : 𝒵' ⥤ 𝒵} {Z : ℰ ⥤ 𝒵} {Z' : ℰ' ⥤ 𝒵'}
  (adjφ : φu ⊣ φl) (adjτ : τu ⊣ τl) (σ : φl ⋙ Z ⟶ Z' ⋙ τl)

/-- The transpose of a comparison of right adjoints is natural. -/
theorem transposeComparison_naturality {N N' : ℰ} (f : N ⟶ N') :
    τu.map (Z.map f) ≫ transposeComparison adjφ adjτ σ N' =
      transposeComparison adjφ adjτ σ N ≫ Z'.map (φu.map f) := by
  simp only [transposeComparison]
  rw [← adjτ.homEquiv_naturality_left_symm, ← adjτ.homEquiv_naturality_right_symm]
  congr 1
  have hη := adjφ.unit.naturality f
  have hσ := σ.naturality (φu.map f)
  simp only [Functor.comp_map, Functor.id_map] at hη hσ
  rw [← Z.map_comp_assoc, hη, Z.map_comp, Category.assoc, hσ, Category.assoc]

/-- The transpose of a comparison of right adjoints, as a natural transformation. -/
@[simps]
def transposeComparisonNatTrans : Z ⋙ τu ⟶ φu ⋙ Z' where
  app N := transposeComparison adjφ adjτ σ N
  naturality _ _ f := transposeComparison_naturality adjφ adjτ σ f

variable {a : 𝒵 ⥤ ℰ} {a' : 𝒵' ⥤ ℰ'} (adja : a ⊣ Z) (adja' : a' ⊣ Z')

/-- The lemma `isIso_transposeComparison` with explicit hypotheses. -/
private theorem isIso_transposeComparison_of_isIso (hσ : IsIso σ) (N : ℰ)
    (h₁ : IsIso (adja.counit.app N)) (h₂ : IsIso (adja'.unit.app (τu.obj (Z.obj N)))) :
    IsIso (transposeComparison adjφ adjτ σ N) :=
  isIso_transposeComparison adjφ adjτ adja adja' σ N

end Transpose

section NatTransInv

variable {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (β : F ⟶ G)

/-- The inverse of a natural transformation is natural where it exists. -/
private theorem _root_.CategoryTheory.NatTrans.comp_map_comp_inv_app {N L : C} (f : N ⟶ L)
    (hN : IsIso (β.app N)) (hL : IsIso (β.app L)) {N' : D} (e : N' ⟶ G.obj N) :
    (e ≫ G.map f) ≫ inv (β.app L) = e ≫ inv (β.app N) ≫ F.map f := by
  rw [Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq, Category.assoc, β.naturality, IsIso.inv_hom_id_assoc]

end NatTransInv

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Space

attribute [local instance] modulesMonoidalCategory
attribute [local instance 5000] SheafOfModules.instPreadditive

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Reading

variable (T : BigFppfOver B S hS)

/-- The restriction of modules on the small étale site of `T` to its Zariski site. -/
abbrev zariskiReadingFunctor :=
  SheafOfModules.pushforward.{u} (selfOpensStructureMap B S hS T)

open Opposite in
/-- On an open of `T`, the two structure sheaves have the same sections. -/
theorem bijective_selfOpensStructureMap_hom_app (O : (chartScheme (idEtaleChart B S hS T)).Opens) :
    Function.Bijective ((selfOpensStructureMap B S hS T).hom.app (op O)) := by
  have h1 : Function.Bijective ((forget₂ CommRingCat RingCat).map (Scheme.Opens.topIso O).inv) :=
    ConcreteCategory.bijective_of_isIso _
  have h2 : Function.Bijective ((representedSchemeStructureSheaf B S hS T).obj.map
      ((representedSmallEtaleEquivalence B S hS T).counit.app
        (_root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj T) T.left.property O)).op) :=
    ConcreteCategory.bijective_of_isIso _
  exact h2.comp h1

/-- The map from the structure sheaf of `T` to the Zariski reading of the étale structure sheaf. -/
def zariskiReadingUnitHom :
    SheafOfModules.unit ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf ⟶
      (zariskiReadingFunctor T).obj
        (SheafOfModules.unit (structureRingSheaf B S hS (yonedaSpace B S hS T))) :=
  SheafOfModules.unitToPushforwardObjUnit (selfOpensStructureMap B S hS T)

/-- The map `zariskiReadingUnitHom` is an isomorphism. -/
theorem isIso_zariskiReadingUnitHom : IsIso (zariskiReadingUnitHom T) :=
  SheafOfModules.isIso_of_bijective_val_app _ fun O ↦
    bijective_selfOpensStructureMap_hom_app T O.unop

/-- The map `zariskiReadingUnitHom`, as an isomorphism. -/
def zariskiReadingUnitHomIso :
    SheafOfModules.unit ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf ≅
      (zariskiReadingFunctor T).obj
        (SheafOfModules.unit (structureRingSheaf B S hS (yonedaSpace B S hS T))) :=
  @asIso _ _ _ _ (zariskiReadingUnitHom T) (isIso_zariskiReadingUnitHom T)

/-- The Zariski reading of the structure sheaf is the structure sheaf. -/
def zariskiReadingUnitIso :
    (zariskiReadingFunctor T).obj (SheafOfModules.unit
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)).O))) ≅
      SheafOfModules.unit ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf :=
  (zariskiReadingUnitHomIso T).symm

/-- The restriction to the identity chart is the Zariski reading. -/
def restrictToChartSchemeIdEtaleChartReadingIso
    (N : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)) :
    restrictToChartScheme B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T) N
        (idEtaleChart B S hS T) ≅ (zariskiReadingFunctor T).obj N :=
  restrictToChartSchemeIdEtaleChartIso B S hS T N ≪≫ selfOpensPushforwardIso B S hS T N

/-- The Zariski reading of a tensor product of quasi-coherent modules is the tensor product of the
readings. -/
def zariskiReadingTensorIso
    (P Q : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
    (hP : P.IsQuasicoherentOnSite) (hQ : Q.IsQuasicoherentOnSite) :
    (zariskiReadingFunctor T).obj (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        (structureSheaf B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))).obj P).obj Q) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedSite.toRingedTopos.O).obj
          ((zariskiReadingFunctor T).obj P)).obj ((zariskiReadingFunctor T).obj Q) := by
  refine (zariskiReadingFunctor T).mapIso
      (modulesTensorObjIso B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T) P Q).symm ≪≫
    (restrictToChartSchemeIdEtaleChartReadingIso T (P ⊗ Q)).symm ≪≫
    restrictToChartSchemeIdEtaleChartTensorIso B S hS T P Q hP hQ ≪≫ ?_
  exact ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedSite.toRingedTopos.O).mapIso
      (restrictToChartSchemeIdEtaleChartReadingIso T P)).app _ ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedSite.toRingedTopos.O).obj
          ((zariskiReadingFunctor T).obj P)).mapIso
      (restrictToChartSchemeIdEtaleChartReadingIso T Q)

/-- The Zariski reading of an invertible module is invertible. -/
theorem isInvertible_zariskiReading
    (L : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
    (hL : IsInvertibleModule (yonedaSpace B S hS T) L) :
    DCAG.SheafOfModules.IsInvertible ((BigFppfOver.toScheme B S hS).obj T).presheaf
      ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf.2 ((zariskiReadingFunctor T).obj L) := by
  refine DCAG.SheafOfModules.Picard.isInvertible_map_obj_of_tensorIsoOn
    (structureSheaf B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)).obj _
    ((BigFppfOver.toScheme B S hS).obj T).presheaf
    ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf.2 (zariskiReadingFunctor T)
    (P := fun M ↦ M.IsQuasicoherentOnSite)
    (fun M hM ↦ isQuasicoherentOnSite_of_isInvertible B S hS (yonedaSpace B S hS T) M hM)
    (zariskiReadingUnitIso T) (fun P Q hP hQ ↦ zariskiReadingTensorIso T P Q hP hQ) L hL

/-- The Zariski reading of a quasi-coherent module of finite type is of finite type. -/
theorem isFiniteType_zariskiReading_piece
    (N : Modules.{u, u} B S hS (yoneda.obj T)
      (_root_.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T))
    (hqc : N.IsQuasicoherentOnSite) (hft : N.IsFiniteTypeOnSite) :
    SheafOfModules.IsFiniteType.{u, u, u}
      ((SheafOfModules.pushforward.{u} (selfOpensStructureMap B S hS T)).obj
        N : (chartScheme (idEtaleChart B S hS T)).Modules) := by
  have h5 := isFiniteType_restrictToChart B S hS (X := yonedaSpace B S hS T) N hqc hft
    (idEtaleChart B S hS T)
  let e := restrictToChartIsoRestrictToChartScheme B S hS
      (_root_.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T) N (idEtaleChart B S hS T) ≪≫
    restrictToChartSchemeIdEtaleChartIso B S hS T N ≪≫ selfOpensPushforwardIso B S hS T N
  exact DCAG.SheafOfModules.isFiniteType_of_epi e.hom h5

/-- The left adjoint of the Zariski reading: the associated module on the small étale site ([Stacks,
Tag 03DU]). -/
abbrev zariskiAssociatedFunctor :=
  _root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj T) T.left.property ⋙
    (representedSmallEtaleModuleEquivalence B S hS T).functor

/-- The associated module is left adjoint to the Zariski reading. -/
abbrev zariskiReadingAdj : zariskiAssociatedFunctor T ⊣ zariskiReadingFunctor T :=
  zariskiReadingAdjunction T

/-- The module associated with a quasi-coherent module is quasi-coherent. -/
theorem isQuasicoherentOnSite_zariskiAssociated (M : ((BigFppfOver.toScheme B S hS).obj T).Modules)
    (hM : M.IsQuasicoherent) : ((zariskiAssociatedFunctor T).obj M).IsQuasicoherentOnSite :=
  (isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS T _).2
    (_root_.AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_associatedModule_of_isQuasicoherent
      _ _ _ M hM)

/-- The counit at a quasi-coherent module, as an isomorphism. -/
def zariskiReadingCounitIso
    (N : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
    (hN : N.IsQuasicoherentOnSite) :
    (zariskiAssociatedFunctor T).obj ((zariskiReadingFunctor T).obj N) ≅ N :=
  haveI := isIso_zariskiReadingAdjunction_counit_app T N hN
  asIso ((zariskiReadingAdj T).counit.app N)

/-- The unit at a quasi-coherent module, as an isomorphism. -/
def zariskiReadingUnitIsoApp (M : ((BigFppfOver.toScheme B S hS).obj T).Modules)
    (hM : M.IsQuasicoherent) :
    M ≅ (zariskiReadingFunctor T).obj ((zariskiAssociatedFunctor T).obj M) :=
  haveI := isIso_zariskiReadingAdjunction_unit_app T M hM
  asIso ((zariskiReadingAdj T).unit.app M)

/-- Two quasi-coherent modules with isomorphic Zariski readings are isomorphic. -/
def isoOfZariskiReadingIso
    {N N' : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)}
    (hN : N.IsQuasicoherentOnSite) (hN' : N'.IsQuasicoherentOnSite)
    (e : (zariskiReadingFunctor T).obj N ≅ (zariskiReadingFunctor T).obj N') : N ≅ N' :=
  (zariskiReadingCounitIso T N hN).symm ≪≫ (zariskiAssociatedFunctor T).mapIso e ≪≫
    zariskiReadingCounitIso T N' hN'

/-- The module associated with an invertible module is invertible. -/
theorem isInvertibleModule_zariskiAssociated (L : ((BigFppfOver.toScheme B S hS).obj T).Modules)
    (hL : DCAG.SheafOfModules.IsInvertible
      ((BigFppfOver.toScheme B S hS).obj T).presheaf
      ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf.2 L) :
    IsInvertibleModule (yonedaSpace B S hS T) ((zariskiAssociatedFunctor T).obj L) := by
  obtain ⟨M, ⟨e⟩⟩ := (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit L).1 hL
  have hMs : DCAG.SheafOfModules.IsInvertible ((BigFppfOver.toScheme B S hS).obj T).presheaf
      ((BigFppfOver.toScheme B S hS).obj T).ringCatSheaf.2 M :=
    (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit M).2
      ⟨L, ⟨DCAG.SheafOfModules.tensorSheafBraiding _ _ M L ≪≫ e⟩⟩
  have hLq : L.IsQuasicoherent := @DCAG.Divisors.isQuasicoherent_of_isInvertible _ L hL
  have hMq : M.IsQuasicoherent := @DCAG.Divisors.isQuasicoherent_of_isInvertible _ M hMs
  have hL' := isQuasicoherentOnSite_zariskiAssociated T L hLq
  have hM' := isQuasicoherentOnSite_zariskiAssociated T M hMq
  refine (DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit _).2
    ⟨(zariskiAssociatedFunctor T).obj M,
      ⟨isoOfZariskiReadingIso T ?_ (SheafOfModules.isQuasicoherentOnSite_unit _) ?_⟩⟩
  · exact SheafOfModules.IsQuasicoherentOnSite.of_iso
      (modulesTensorObjIso B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T) _ _)
      (@isQuasicoherentOnSite_tensorObj B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)
        _ _ hL' hM')
  · refine zariskiReadingTensorIso T _ _ hL' hM' ≪≫ ?_ ≪≫ (zariskiReadingUnitIso T).symm
    exact ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedSite.toRingedTopos.O).mapIso
      (zariskiReadingUnitIsoApp T L hLq).symm).app _ ≪≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ((BigFppfOver.toScheme B S hS).obj T).zariskiRingedSite.toRingedTopos.O).obj L).mapIso
      (zariskiReadingUnitIsoApp T M hMq).symm ≪≫ e

/-- The Zariski reading maps epimorphisms of quasi-coherent modules to epimorphisms. -/
theorem epi_zariskiReading_map
    {N₁ N₂ : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)}
    (g : N₁ ⟶ N₂) (hg : Epi g) (h₁ : N₁.IsQuasicoherentOnSite) (h₂ : N₂.IsQuasicoherentOnSite) :
    Epi ((SheafOfModules.pushforward.{u} (selfOpensStructureMap B S hS T)).map g) :=
  Adjunction.epi_map_of_isIso_counit (zariskiReadingAdjunction T)
    (SheafOfModules.isQuasicoherent _)
    (fun φ h₁ h₂ => @DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel
      _ _ _ φ h₁ h₂)
    (fun Y hY ↦ isIso_zariskiReadingAdjunction_unit_app T Y hY) g hg
    (isIso_zariskiReadingAdjunction_counit_app T N₁ h₁)
    (isIso_zariskiReadingAdjunction_counit_app T N₂ h₂)
    (isQuasicoherent_zariskiReading_piece T N₁ h₁) (isQuasicoherent_zariskiReading_piece T N₂ h₂)

variable {T} in
/-- The Zariski reading of an invertible quotient. -/
def zariskiReadingInvertibleQuotient
    {N : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)}
    (hN : N.IsQuasicoherentOnSite) (Q : InvertibleQuotient (yonedaSpace B S hS T) N) :
    DCAG.Divisors.InvertibleQuotient ((BigFppfOver.toScheme B S hS).obj T)
      ((zariskiReadingFunctor T).obj N) where
  L := (zariskiReadingFunctor T).obj Q.L
  invertible := isInvertible_zariskiReading T Q.L Q.invertible
  q := (zariskiReadingFunctor T).map Q.q
  epi := epi_zariskiReading_map T Q.q Q.epi hN
    (isQuasicoherentOnSite_of_isInvertibleModule (yonedaSpace B S hS T) Q.L Q.invertible)

variable {T}

/-- The module of an invertible quotient is quasi-coherent. -/
private theorem isQuasicoherentOnSite_invertibleQuotient_L {N}
    (Q : InvertibleQuotient (yonedaSpace B S hS T) N) : Q.L.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_of_isInvertibleModule _ Q.L Q.invertible

/-- Two invertible quotients of a quasi-coherent module are isomorphic if and only if their Zariski
readings are. -/
theorem zariskiReadingInvertibleQuotient_isEquivalent_iff
    {N : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)}
    (hN : N.IsQuasicoherentOnSite) (Q R : InvertibleQuotient (yonedaSpace B S hS T) N) :
    (zariskiReadingInvertibleQuotient hN Q).IsEquivalent (zariskiReadingInvertibleQuotient hN R) ↔
      Q.IsEquivalent R := by
  have hQ := isQuasicoherentOnSite_invertibleQuotient_L Q
  have hR := isQuasicoherentOnSite_invertibleQuotient_L R
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨isoOfZariskiReadingIso T hQ hR α,
      Adjunction.comp_inv_counit_comp_map_comp_counit (zariskiReadingAdj T)
        (isIso_zariskiReadingAdjunction_counit_app T N hN)
        (isIso_zariskiReadingAdjunction_counit_app T Q.L hQ)
        (isIso_zariskiReadingAdjunction_counit_app T R.L hR) Q.q R.q α hα⟩
  · rintro ⟨β, hβ⟩
    exact ⟨(zariskiReadingFunctor T).mapIso β,
      ((zariskiReadingFunctor T).map_comp Q.q β.hom).symm.trans
        (congrArg (zariskiReadingFunctor T).map hβ)⟩

/-- The invertible quotient associated with one of the Zariski reading. -/
def associatedInvertibleQuotient
    {N : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)}
    (hN : N.IsQuasicoherentOnSite)
    (Q : DCAG.Divisors.InvertibleQuotient ((BigFppfOver.toScheme B S hS).obj T)
      ((zariskiReadingFunctor T).obj N)) :
    InvertibleQuotient (yonedaSpace B S hS T) N where
  L := (zariskiAssociatedFunctor T).obj Q.L
  invertible := isInvertibleModule_zariskiAssociated T Q.L Q.invertible
  q := (zariskiReadingCounitIso T N hN).inv ≫ (zariskiAssociatedFunctor T).map Q.q
  epi := by
    have : (zariskiAssociatedFunctor T).IsLeftAdjoint := (zariskiReadingAdj T).isLeftAdjoint
    have h : Epi ((zariskiAssociatedFunctor T).map Q.q) :=
      @Functor.map_epi _ _ _ _ _ (Functor.preservesEpimorphisms_of_isLeftAdjoint _) _ _ Q.q Q.epi
    exact @epi_comp _ _ _ _ _ _ (@IsIso.epi_of_iso _ _ _ _ _
      (Iso.isIso_inv (zariskiReadingCounitIso T N hN))) _ h

/-- The Zariski reading of the associated invertible quotient is isomorphic to the given one. -/
theorem isEquivalent_zariskiReadingInvertibleQuotient_associated
    {N : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)}
    (hN : N.IsQuasicoherentOnSite)
    (Q : DCAG.Divisors.InvertibleQuotient ((BigFppfOver.toScheme B S hS).obj T)
      ((zariskiReadingFunctor T).obj N)) :
    Q.IsEquivalent (zariskiReadingInvertibleQuotient hN (associatedInvertibleQuotient hN Q)) :=
  ⟨zariskiReadingUnitIsoApp T Q.L
      (@DCAG.Divisors.isQuasicoherent_of_isInvertible _ Q.L Q.invertible),
    Adjunction.comp_unit_eq_map_inv_counit_comp (zariskiReadingAdj T)
      (isIso_zariskiReadingAdjunction_counit_app T N hN) Q.q⟩

variable (T) in
/-- The invertible quotients of a quasi-coherent module are those of its Zariski reading, up to
isomorphism. -/
def invertibleQuotientClassZariskiEquiv
    (N : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
    (hN : N.IsQuasicoherentOnSite) :
    InvertibleQuotientClass (yonedaSpace B S hS T) N ≃
      DCAG.Divisors.InvertibleQuotientClass ((BigFppfOver.toScheme B S hS).obj T)
        ((zariskiReadingFunctor T).obj N) :=
  Equiv.ofBijective
    (Quotient.map (zariskiReadingInvertibleQuotient hN)
      fun Q R h ↦ (zariskiReadingInvertibleQuotient_isEquivalent_iff hN Q R).2 h)
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun Q R h ↦
        Quotient.sound ((zariskiReadingInvertibleQuotient_isEquivalent_iff hN Q R).1
          (Quotient.exact h)),
      fun c ↦ Quotient.inductionOn c fun Q ↦
        ⟨Quotient.mk _ (associatedInvertibleQuotient hN Q),
          Quotient.sound ((DCAG.Divisors.invertibleQuotientSetoid _ _).symm
            (isEquivalent_zariskiReadingInvertibleQuotient_associated hN Q))⟩⟩

/-- The bijection maps the class of `Q` to the class of its Zariski reading. -/
@[simp]
theorem invertibleQuotientClassZariskiEquiv_mk
    (N : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
    (hN : N.IsQuasicoherentOnSite) (Q : InvertibleQuotient (yonedaSpace B S hS T) N) :
    invertibleQuotientClassZariskiEquiv T N hN (Quotient.mk _ Q) =
      Quotient.mk (DCAG.Divisors.invertibleQuotientSetoid _ _)
        (zariskiReadingInvertibleQuotient hN Q) :=
  rfl

end Reading

section BaseChange

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf (ringedSpaceHom)

variable {T T' : BigFppfOver B S hS} (τ : T' ⟶ T)

/-- The base change map of the Zariski reading along `τ : T' ⟶ T`. -/
def zariskiReadingPullbackHom :
    zariskiReadingFunctor T ⋙ Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map τ) ⟶
      modulePullback B S hS (representedSpaceMap B S hS τ) ⋙ zariskiReadingFunctor T' :=
  Adjunction.transposeComparisonNatTrans (etaleModuleAdjunction (representedSpaceMap B S hS τ))
    (DCAG.RingedSpace.pullbackAdjunction (ringedSpaceHom ((BigFppfOver.toScheme B S hS).map τ)))
    (zariskiDirectImageNatTrans τ)

/-- The base change map is the transpose of the comparison of direct images. -/
theorem zariskiReadingPullbackHom_app
    (M : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)) :
    (zariskiReadingPullbackHom τ).app M =
      Adjunction.transposeComparison (etaleModuleAdjunction (representedSpaceMap B S hS τ))
        (DCAG.RingedSpace.pullbackAdjunction
          (ringedSpaceHom ((BigFppfOver.toScheme B S hS).map τ)))
        (zariskiDirectImageNatTrans τ) M :=
  rfl

/-- The base change map is an isomorphism at a quasi-coherent module. -/
theorem isIso_zariskiReadingPullbackHom_app
    (M : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
    (hM : M.IsQuasicoherentOnSite) : IsIso ((zariskiReadingPullbackHom τ).app M) :=
  Adjunction.isIso_transposeComparison_of_isIso _ _ _ (zariskiReadingAdjunction T)
    (zariskiReadingAdjunction T') (isIso_zariskiDirectImageNatTrans τ) M
    (isIso_zariskiReadingAdjunction_counit_app T M hM)
    (isIso_zariskiReadingAdjunction_unit_app T' ((DCAG.RingedSpace.pullbackFunctor
      (ringedSpaceHom ((BigFppfOver.toScheme B S hS).map τ))).obj
        ((SheafOfModules.pushforward (selfOpensStructureMap B S hS T)).obj M))
      (DCAG.Modules.isQuasicoherent_pullback ((BigFppfOver.toScheme B S hS).map τ) _
        (isQuasicoherent_zariskiReading_piece T M hM)))

/-- The Zariski reading of a quasi-coherent module commutes with pullback along `τ`. -/
def zariskiReadingPullbackIso
    (M : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
    (hM : M.IsQuasicoherentOnSite) :
    (Scheme.Modules.pullback ((BigFppfOver.toScheme B S hS).map τ)).obj
        ((zariskiReadingFunctor T).obj M) ≅
      (zariskiReadingFunctor T').obj
        ((modulePullback B S hS (representedSpaceMap B S hS τ)).obj M) :=
  @asIso _ _ _ _ ((zariskiReadingPullbackHom τ).app M) (isIso_zariskiReadingPullbackHom_app τ M hM)

/-- The bijection of invertible quotients commutes with base change along `τ`. -/
theorem invertibleQuotientClassZariskiEquiv_baseChange
    (N : Modules.{u, u} B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T))
    (hN : N.IsQuasicoherentOnSite)
    (N' : Modules.{u, u} B S hS (yoneda.obj T') (isAlgebraicSpace_yoneda B S hS T'))
    (hN' : N'.IsQuasicoherentOnSite)
    (eN : N' ≅ (modulePullback B S hS (representedSpaceMap B S hS τ)).obj N)
    (c : InvertibleQuotientClass (yonedaSpace B S hS T) N) :
    invertibleQuotientClassZariskiEquiv T' N' hN'
        (invertibleQuotientBaseChangeClass
          (representedSpaceMap B S hS τ : yonedaSpace B S hS T' ⟶ yonedaSpace B S hS T) eN c) =
      DCAG.ProjectiveBundleQuotients.baseChangeClass ((BigFppfOver.toScheme B S hS).map τ)
        ((zariskiReadingFunctor T').mapIso eN ≪≫ (zariskiReadingPullbackIso τ N hN).symm)
        (invertibleQuotientClassZariskiEquiv T N hN c) := by
  induction c using Quotient.ind with
  | _ Q =>
    have hQL := isQuasicoherentOnSite_invertibleQuotient_L Q
    exact Quotient.sound ⟨(zariskiReadingPullbackIso τ Q.L hQL).symm,
      (congrArg (· ≫ @inv _ _ _ _ ((zariskiReadingPullbackHom τ).app Q.L)
        (isIso_zariskiReadingPullbackHom_app τ Q.L hQL))
        ((zariskiReadingFunctor T').map_comp eN.hom
          ((modulePullback B S hS (representedSpaceMap B S hS τ)).map Q.q))).trans
      (NatTrans.comp_map_comp_inv_app (zariskiReadingPullbackHom τ) Q.q
        (isIso_zariskiReadingPullbackHom_app τ N hN) (isIso_zariskiReadingPullbackHom_app τ Q.L hQL)
        ((zariskiReadingFunctor T').map eN.hom))⟩

end BaseChange

end AlgebraicGeometry.Space

end
