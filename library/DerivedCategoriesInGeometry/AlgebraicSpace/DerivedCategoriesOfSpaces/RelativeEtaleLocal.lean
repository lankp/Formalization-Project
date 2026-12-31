/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RelativeEtaleLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentEtaleLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RelativeBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceEtaleLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InverseImageSliceTensor
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ChartsOverCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedPullbackGeometricStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.RelativeTorAmplitudeAffine

/-!
# Relatively perfect complexes on algebraic spaces are étale local

Let `a : X' ⟶ X` and `b : Y' ⟶ Y` be étale with `f ∘ a = b ∘ f'`, where `f` and `f'` are flat and
locally of finite presentation. Étale morphisms do not change the étale local rings. So the stalks
of `La^* E` over `Y'` and those of `E` over `Y` have the same Tor amplitude.

## Main results

* `hasTorAmplitudeCanonical_relativeStalk_smallEtaleDerivedModulePullback_iff`: the comparison of
  the stalks.
* `isPerfectRelativeToCanonical_smallEtaleDerivedModulePullback_of_isEtale`: if `E` is `Y`-perfect,
  then `La^* E` is `Y'`-perfect.
* `AlgebraicGeometry.Space.isPerfectRelativeToCanonical_of_forall_isEtale`: a complex is `Y`-perfect
  if its pullbacks along a jointly surjective family of such squares are relatively perfect.

## References

* [Stacks Project, Tag 0DKQ](https://stacks.math.columbia.edu/tag/0DKQ)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
-/

@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Space.sheafTensor_additive_inverseImageRingedSite_over
  AlgebraicGeometry.Space.sheafTensor_obj_additive_inverseImageRingedSite_over
  AlgebraicGeometry.Space.hasMapBifunctor_sheafTensor_inverseImageRingedSite_over

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.TorAmplitude

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Étale morphisms do not change the stalk rings -/

section Rings

/-- The map of étale local rings of an étale morphism is bijective. -/
theorem bijective_etaleLocalRingMap_of_isEtale {Y X : AlgebraicSpaces B S hS} (φ : Y ⟶ X)
    (hφ : IsEtale B S hS φ.hom) (y : GeometricPoint B S hS Y.1) :
    Function.Bijective (etaleLocalRingMap Y.2 φ.hom y) := by
  rw [← eq_etaleLocalRingMap Y.2 φ.hom y
    (isEtaleLocalRingMap_etaleLocalRingIsoOfIsEtale_inv B S hS φ hφ y)]
  exact (etaleLocalRingIsoOfIsEtale B S hS φ hφ y).symm.commRingCatIsoToRingEquiv.bijective

/-- The map of stalk rings of an étale morphism, along which the pullback of modules extends
scalars, is bijective. -/
theorem bijective_smallEtaleStalkPullbackRingMap_of_isEtale {X' X : AlgebraicSpaces B S hS}
    (a : X' ⟶ X) (ha : IsEtale B S hS a.hom) (x' : GeometricPoint B S hS X'.1) :
    Function.Bijective (smallEtaleStalkPullbackRingMap B S hS a x') := by
  have heq : smallEtaleStalkPullbackRingMap B S hS a x' =
      (pointStalkRingEquiv B S hS X' x').symm.toRingHom.comp
        ((etaleLocalRingMap X'.2 a.hom x').comp
          (pointStalkRingEquiv B S hS X (geometricPointMap a.hom x')).toRingHom) := by
    rw [← pointStalkRingEquiv_comp_smallEtaleStalkPullbackRingMap B S hS a x']
    exact RingHom.ext fun z => ((pointStalkRingEquiv B S hS X' x').symm_apply_apply _).symm
  rw [heq]
  exact (pointStalkRingEquiv B S hS X' x').symm.bijective.comp
    ((bijective_etaleLocalRingMap_of_isEtale a ha x').comp
      (pointStalkRingEquiv B S hS X (geometricPointMap a.hom x')).bijective)

variable {X' X Y' Y : AlgebraicSpaces B S hS} (a : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
  (b : Y' ⟶ Y) (x' : GeometricPoint B S hS X'.1)

/-- In a commutative square with étale `b : Y' ⟶ Y`, the map from the stalk of `f⁻¹ 𝒪_Y` to that of
`f'⁻¹ 𝒪_{Y'}` is bijective. -/
theorem bijective_relativeBaseStalkMap_of_isEtale (hb : IsEtale B S hS b.hom)
    (w : a ≫ f = f' ≫ b) : Function.Bijective (relativeBaseStalkMap a f' f b x' w) :=
  (relativeStalkRingEquiv f' x').symm.bijective.comp
    (((bijective_etaleLocalRingMap_of_isEtale b hb (geometricPointMap f'.hom x')).comp
      (RingEquiv.bijective (Iso.commRingCatIsoToRingEquiv (eqToIso
        (congrArg (etaleLocalRing B S hS Y.1)
          (congrArg (fun k : X' ⟶ Y => geometricPointMap k.hom x') w)))))).comp
      (relativeStalkRingEquiv f (geometricPointMap a.hom x')).bijective)

/-- The square of stalk rings of a commutative square of algebraic spaces commutes. -/
theorem smallEtaleStalkPullbackRingMap_comp_relativeStalkMap (w : a ≫ f = f' ≫ b) :
    (smallEtaleStalkPullbackRingMap B S hS a x').comp
        (relativeStalkMap f (geometricPointMap a.hom x')) =
      (relativeStalkMap f' x').comp (relativeBaseStalkMap a f' f b x' w) := by
  have hw : a.hom ≫ f.hom = f'.hom ≫ b.hom := congrArg (fun k : X' ⟶ Y => k.hom) w
  refine RingHom.ext fun r => (pointStalkRingEquiv B S hS X' x').injective ?_
  have h1 := RingHom.congr_fun (pointStalkRingEquiv_comp_smallEtaleStalkPullbackRingMap B S hS a x')
    (relativeStalkMap f (geometricPointMap a.hom x') r)
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe] at h1 ⊢
  rw [h1, pointStalkRingEquiv_relativeStalkMap, pointStalkRingEquiv_relativeStalkMap,
    relativeStalkRingEquiv_relativeBaseStalkMap]
  refine (RingHom.congr_fun (etaleLocalRingMap_comp X'.2 X.2 a.hom f.hom x') _).trans ?_
  refine (RingHom.congr_fun (etaleLocalRingMap_eq_of_hom_eq B S hS X'.2 hw x') _).trans ?_
  exact (RingHom.congr_fun (etaleLocalRingMap_comp X'.2 Y'.2 f'.hom b.hom x') _).symm

/-- In a commutative square with étale `b : Y' ⟶ Y`, the isomorphism from the stalk of `f⁻¹ 𝒪_Y` to
that of `f'⁻¹ 𝒪_{Y'}`. -/
def relativeBaseStalkRingEquiv (hb : IsEtale B S hS b.hom) (w : a ≫ f = f' ≫ b) :
    relativeStalkRing f (geometricPointMap a.hom x') ≃+* relativeStalkRing f' x' :=
  RingEquiv.ofBijective _ (bijective_relativeBaseStalkMap_of_isEtale a f' f b x' hb w)

end Rings

/-! ### Restriction of scalars after an invertible extension of scalars -/

section ModuleCat

variable {R A R' C : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing C]

/-- Consider a commutative square of rings with a bijective map along which scalars are extended,
and an isomorphism opposite to it. Extension of scalars followed by restriction is restriction of
scalars. -/
def restrictScalarsIsoExtendScalarsRestrictScalars (ψ : R →+* A) (ψ' : R' →+* C) (φ : A →+* C)
    (hφ : Function.Bijective φ) (σ : R ≃+* R') (h : φ.comp ψ = ψ'.comp σ.toRingHom) :
    ModuleCat.restrictScalars.{u} ψ ≅
      ModuleCat.extendScalars.{u, u, u} φ ⋙ ModuleCat.restrictScalars ψ' ⋙
        ModuleCat.restrictScalars σ.toRingHom :=
  haveI : (ModuleCat.restrictScalars.{u} φ).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (RingEquiv.ofBijective φ hφ)
  haveI := (ModuleCat.extendRestrictScalarsAdj.{u} φ).isEquivalence_left_of_isEquivalence_right
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (asIso (ModuleCat.extendRestrictScalarsAdj.{u} φ).unit) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((ModuleCat.restrictScalarsComp' ψ φ (φ.comp ψ) rfl).symm ≪≫
      ModuleCat.restrictScalarsComp' σ.toRingHom ψ' (φ.comp ψ) h)

/-- The isomorphism `restrictScalarsIsoExtendScalarsRestrictScalars` for complexes. -/
def restrictScalarsComplexIsoExtendScalarsRestrictScalars (ψ : R →+* A) (ψ' : R' →+* C)
    (φ : A →+* C) (hφ : Function.Bijective φ) (σ : R ≃+* R')
    (h : φ.comp ψ = ψ'.comp σ.toRingHom) (M : CochainComplex (ModuleCat.{u} A) ℤ) :
    ((ModuleCat.restrictScalars σ.toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((ModuleCat.restrictScalars ψ').mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((ModuleCat.extendScalars.{u, u, u} φ).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj M)) ≅
      ((ModuleCat.restrictScalars ψ).mapHomologicalComplex (ComplexShape.up ℤ)).obj M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => ((restrictScalarsIsoExtendScalarsRestrictScalars ψ ψ' φ hφ σ h).app (M.X i)).symm)
    (fun i j _ => ((restrictScalarsIsoExtendScalarsRestrictScalars ψ ψ' φ hφ σ h).inv.naturality
      (M.d i j)).symm)

end ModuleCat

/-! ### The stalk comparison -/

section Stalk

open AlgebraicGeometry.BaseChangeTorAmplitude (hasTorAmplitudeCanonical_of_iso)

variable {X' X Y' Y : AlgebraicSpaces B S hS} (a : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
  (b : Y' ⟶ Y)

/-- Every object of `D(𝒪_X)` is given by a K-flat complex. -/
private theorem exists_smallEtaleModuleKFlat_iso
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    ∃ P : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ,
      smallEtaleModuleKFlat B S hS X ((HomotopyCategory.quotient _ _).obj P) ∧
        Nonempty (DerivedCategory.Q.obj P ≅ E) := by
  obtain ⟨P, s, hs, hP, -⟩ :=
    exists_kFlat_resolution_kFlat_geometricStalks X (DerivedCategory.Q.objPreimage E)
  exact ⟨P, hP, ⟨@asIso _ _ _ _ (DerivedCategory.Q.map s)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ s).2 hs) ≪≫
      DerivedCategory.Q.objObjPreimageIso E⟩⟩

/-- Let `f ∘ a = b ∘ f'` with `a` and `b` étale. The stalk of `La^* E` at a geometric point `x'` of
`X'` has Tor amplitude in `[lo, hi]` over the stalk of `f'⁻¹ 𝒪_{Y'}` if and only if the stalk of `E`
at `a x'` has it over the stalk of `f⁻¹ 𝒪_Y`. -/
theorem hasTorAmplitudeCanonical_relativeStalk_smallEtaleDerivedModulePullback_iff
    (ha : IsEtale B S hS a.hom) (hb : IsEtale B S hS b.hom) (w : a ≫ f = f' ≫ b)
    (x' : GeometricPoint B S hS X'.1)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (lo hi : ℤ) :
    HasTorAmplitudeCanonical (relativeStalkRing f' x')
      ((DCAG.derivedModuleFiber (etaleSitePoint B S hS X'.1 x' X'.2)
        (inverseImageRingedSite B S hS f').O).obj ((derivedScalarRestriction B S hS f').obj
          ((smallEtaleDerivedModulePullback B S hS a).obj E))) lo hi ↔
      HasTorAmplitudeCanonical (relativeStalkRing f (geometricPointMap a.hom x'))
        ((DCAG.derivedModuleFiber (etaleSitePoint B S hS X.1 (geometricPointMap a.hom x') X.2)
          (inverseImageRingedSite B S hS f).O).obj ((derivedScalarRestriction B S hS f).obj E))
        lo hi := by
  let x := geometricPointMap a.hom x'
  obtain ⟨P, hP, ⟨eP⟩⟩ := exists_smallEtaleModuleKFlat_iso E
  let M := stalkComplex x P
  let e₁ := (DCAG.derivedModuleFiber (etaleSitePoint B S hS X'.1 x' X'.2)
        (inverseImageRingedSite B S hS f').O).mapIso
        ((derivedScalarRestriction B S hS f').mapIso
          ((smallEtaleDerivedModulePullback B S hS a).mapIso eP.symm ≪≫
            derivedPullbackObjIsoOfIsKFlat B S hS a P hP)) ≪≫
      derivedRelativeStalkIso f' x' _ ≪≫
      DerivedCategory.Q.mapIso
        (((ModuleCat.restrictScalars (relativeStalkMap f' x')).mapHomologicalComplex
          (ComplexShape.up ℤ)).mapIso (pullbackStalkComplexIso a x' P))
  let e₂ := (DCAG.derivedModuleFiber (etaleSitePoint B S hS X.1 x X.2)
        (inverseImageRingedSite B S hS f).O).mapIso
        ((derivedScalarRestriction B S hS f).mapIso eP.symm) ≪≫
      derivedRelativeStalkIso f x P
  let σ := relativeBaseStalkRingEquiv a f' f b x' hb w
  let e₃ := restrictScalarsComplexIsoExtendScalarsRestrictScalars (relativeStalkMap f x)
    (relativeStalkMap f' x') (smallEtaleStalkPullbackRingMap B S hS a x')
    (bijective_smallEtaleStalkPullbackRingMap_of_isEtale a ha x') σ
    (smallEtaleStalkPullbackRingMap_comp_relativeStalkMap a f' f b x' w) M
  have key := AffineRelativeTorAmplitude.hasTorAmplitudeCanonical_restrictScalars_ringEquiv_iff
    σ (((ModuleCat.restrictScalars (relativeStalkMap f' x')).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (((ModuleCat.extendScalars
        (smallEtaleStalkPullbackRingMap B S hS a x')).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)) lo hi
  exact ⟨fun h => hasTorAmplitudeCanonical_of_iso (DerivedCategory.Q.mapIso e₃ ≪≫ e₂.symm) lo hi
      (key.2 (hasTorAmplitudeCanonical_of_iso e₁ lo hi h)),
    fun h => hasTorAmplitudeCanonical_of_iso e₁.symm lo hi
      (key.1 (hasTorAmplitudeCanonical_of_iso (e₂ ≪≫ DerivedCategory.Q.mapIso e₃.symm) lo hi h))⟩

end Stalk

/-! ### Relative perfectness along étale squares -/

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

section EtaleLocal

variable {X' X Y' Y : AlgebraicSpaces B S hS} (a : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
  (b : Y' ⟶ Y)

/-- Let `V` be an étale chart of `X'` and `a : X' ⟶ X` étale. A lift to `V` of a geometric point of
`X` is a lift of a geometric point of `X'` over it. -/
theorem exists_geometricPoint_of_smallEtalePostcomp (ha : IsEtale B S hS a.hom)
    (V : SmallEtale B S hS X'.1) (x : GeometricPoint B S hS X.1)
    (q : (etaleSitePoint B S hS X.1 x X.2).fiber.obj ((smallEtalePostcomp B S hS a ha).obj V)) :
    ∃ (x' : GeometricPoint B S hS X'.1) (_ : (etaleSitePoint B S hS X'.1 x' X'.2).fiber.obj V),
      geometricPointMap a.hom x' = x := by
  obtain ⟨⟨c, cont, tb, v⟩, hx⟩ := x
  obtain ⟨q, hq⟩ := q
  refine ⟨⟨⟨c, cont, tb, V.obj.hom.app _ q⟩, hx⟩, ⟨q, rfl⟩, Subtype.ext ?_⟩
  exact congrArg (fun t => (⟨c, cont, tb, t⟩ : FieldValuedPoint B S hS X.1)) hq

/-- A complex has Tor amplitude in an interval on a slice if its stalks have it at every geometric
point of the slice. -/
private theorem hasTorAmplitude_slice_of_forall_geometricPoint {A C : AlgebraicSpaces B S hS}
    (g : A ⟶ C) (E : DerivedCategory (Modules.{u, u} B S hS A.1 A.2))
    (V : (inverseImageRingedSite B S hS g).C) (lo hi : ℤ)
    (h : ∀ (x : GeometricPoint B S hS A.1) (_ : (etaleSitePoint B S hS A.1 x A.2).fiber.obj V),
      HasTorAmplitudeCanonical (relativeStalkRing g x)
        ((DCAG.derivedModuleFiber (etaleSitePoint B S hS A.1 x A.2)
          (inverseImageRingedSite B S hS g).O).obj ((derivedScalarRestriction B S hS g).obj E))
        lo hi) :
    (canonicalSliceDerivedTensorProduct B S hS g V).HasTorAmplitude
      (((inverseImageRingedSite B S hS g).derivedRestriction V).obj
        ((derivedScalarRestriction B S hS g).obj E)) lo hi := by
  refine
    DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_of_forall_derivedModuleFiber_family
    _ _ lo hi
    (fun ψ : Σ x : GeometricPoint B S hS A.1, (etaleSitePoint B S hS A.1 x A.2).fiber.obj V =>
      (etaleSitePoint B S hS A.1 ψ.1 A.2).over ψ.2)
    (isConservativeFamilyOfPoints_etaleSitePointOver B S hS A.2 V) fun ψ => ?_
  exact (RingedSite.hasTorAmplitudeCanonical_derivedModuleFiber_derivedRestriction_iff
    (inverseImageRingedSite B S hS g) (etaleSitePoint B S hS A.1 ψ.1 A.2) ψ.2 _ lo hi).2
    (h ψ.1 ψ.2)

variable (hfl : IsFlat B S hS f.hom) (hlfp : IsLocallyOfFinitePresentation B S hS f.hom)
  (hfl' : IsFlat B S hS f'.hom) (hlfp' : IsLocallyOfFinitePresentation B S hS f'.hom)

/-- Let `f ∘ a = b ∘ f'` with `a` and `b` étale and `f` and `f'` flat and locally of finite
presentation. If `K` in `D(𝒪_X)` is `Y`-perfect, then `La^* K` is `Y'`-perfect. -/
theorem isPerfectRelativeToCanonical_smallEtaleDerivedModulePullback_of_isEtale
    (ha : IsEtale B S hS a.hom) (hb : IsEtale B S hS b.hom) (w : a ≫ f = f' ≫ b)
    (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hK : IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hfl hlfp K) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f' hfl' hlfp'
      ((smallEtaleDerivedModulePullback B S hS a).obj K) := by
  refine ⟨isPseudoCoherent_smallEtaleDerivedModulePullback a K hK.1, fun U' => ?_⟩
  let P : SmallEtale B S hS X.1 → Prop := fun W => ∃ lo hi : ℤ,
    ∀ (x : GeometricPoint B S hS X.1) (_ : (etaleSitePoint B S hS X.1 x X.2).fiber.obj W),
      HasTorAmplitudeCanonical (relativeStalkRing f x)
        ((DCAG.derivedModuleFiber (etaleSitePoint B S hS X.1 x X.2)
          (inverseImageRingedSite B S hS f).O).obj ((derivedScalarRestriction B S hS f).obj K))
        lo hi
  let R : Presieve U' := fun V' _ => ∃ (W : SmallEtale B S hS X.1) (q : V'.1.left ⟶ W.1.left),
    yoneda.map q ≫ W.1.hom = V'.1.hom ≫ a.hom ∧ P W
  refine ⟨R, ?_, fun V' k ⟨W, q, hq, lo, hi, hW⟩ => ⟨lo, hi, ?_⟩⟩
  · exact generate_mem_topology_chartsOver_of_cover a P
      (fun W => (exists_cover_hasTorAmplitudeCanonical_relativeStalk f hfl hlfp K hK W).imp
        fun R hR => ⟨hR.1, fun V k hk => hR.2 k hk⟩)
      (fun m ⟨lo, hi, hab⟩ =>
        ⟨lo, hi, fun x p => hab x ((etaleSitePoint B S hS X.1 x X.2).fiber.map m p)⟩)
      U'
  · refine hasTorAmplitude_slice_of_forall_geometricPoint f' _ V' lo hi fun x' p => ?_
    refine (hasTorAmplitudeCanonical_relativeStalk_smallEtaleDerivedModulePullback_iff a f' f b
      ha hb w x' K lo hi).2 (hW _ ⟨p.1 ≫ q, ?_⟩)
    exact (congrArg (fun α => α.app (op x'.val.siteObject) p.1) hq).trans
      (congrArg (a.hom.app (op x'.val.siteObject)) p.2)

omit hfl hlfp in
/-- Let `X` be covered by the images of étale morphisms `a_i : X_i ⟶ X`, and `P` a property of étale
charts of `X`. If every étale chart `V` of an `X_i` has a covering by charts that have `P` as charts
of `X`, then so has every étale chart of `X`. -/
theorem generate_mem_topology_of_forall_smallEtalePostcomp {ι : Type*}
    {Xi : ι → AlgebraicSpaces B S hS} (ai : ∀ i, Xi i ⟶ X) (ha : ∀ i, IsEtale B S hS (ai i).hom)
    (hsurj : ∀ x : points B S hS X.1, ∃ i, ∃ y : points B S hS (Xi i).1,
      pointsMap B S hS _ (ai i).hom y = x)
    (P : SmallEtale B S hS X.1 → Prop)
    (hP : ∀ i (V : SmallEtale B S hS (Xi i).1), ∃ R : Presieve V,
      Sieve.generate R ∈ SmallEtale.topology B S hS (Xi i).1 V ∧
        ∀ ⦃W : SmallEtale B S hS (Xi i).1⦄ (k : W ⟶ V), R k →
          P ((smallEtalePostcomp B S hS (ai i) (ha i)).obj W))
    (U : SmallEtale B S hS X.1) :
    Sieve.generate (fun (V : SmallEtale B S hS X.1) (_ : V ⟶ U) => P V) ∈
      SmallEtale.topology B S hS X.1 U := by
  rw [SmallEtale.mem_topology_iff_exists_mem_range]
  intro z
  obtain ⟨u, rfl⟩ := surjective_pointsToScheme B S hS U.1.left z
  obtain ⟨i, y, hy⟩ := hsurj (pointsMap B S hS _ U.1.hom u)
  obtain ⟨V, p, hp, w', hw⟩ := exists_chart_lift_of_isEtale B S hS (ai i) (ha i) U u y hy.symm
  obtain ⟨R₀, hR₀, hR₀P⟩ := hP i V
  obtain ⟨W', m₁, ⟨W'', m', m'', hm'', rfl⟩, w'', hw''⟩ :=
    (SmallEtale.mem_topology_iff_exists_mem_range B S hS (Xi i).1 _).1 hR₀ w'
  let Wx : SmallEtale B S hS X.1 := (smallEtalePostcomp B S hS (ai i) (ha i)).obj W''
  have hm''w : yoneda.map ((SmallEtale.toOver B S hS (Xi i).1).map m'') ≫ V.1.hom = W''.1.hom :=
    CostructuredArrow.w m''.hom
  let gx : Wx ⟶ U := ObjectProperty.homMk (CostructuredArrow.homMk
    ((SmallEtale.toOver B S hS (Xi i).1).map m'' ≫ p) (by
      change yoneda.map (_ ≫ p) ≫ U.1.hom = W''.1.hom ≫ (ai i).hom
      rw [Functor.map_comp, Category.assoc, hp, ← Category.assoc, hm''w]))
  refine ⟨Wx, gx, Sieve.le_generate _ _ _ (hR₀P m'' hm''), ?_⟩
  refine ⟨(BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS (Xi i).1).map m') w'',
    ?_⟩
  change (BigFppfOver.toScheme B S hS).map
    ((SmallEtale.toOver B S hS (Xi i).1).map m'' ≫ p) _ = _
  rw [← hw, ← hw'']
  simp only [Functor.map_comp, Scheme.Hom.comp_apply]

/-- Let `f ∘ a_i = b_i ∘ f'_i` with `a_i` and `b_i` étale, `f` and `f'_i` flat and locally of finite
presentation, and `X` covered by the images of the `a_i`. If every `La_i^* K` is `Y'_i`-perfect,
then `K` is `Y`-perfect. -/
theorem isPerfectRelativeToCanonical_of_forall_isEtale {ι : Type*}
    {Xi Yi : ι → AlgebraicSpaces B S hS} (ai : ∀ i, Xi i ⟶ X) (fi : ∀ i, Xi i ⟶ Yi i)
    (bi : ∀ i, Yi i ⟶ Y) (hfli : ∀ i, IsFlat B S hS (fi i).hom)
    (hlfpi : ∀ i, IsLocallyOfFinitePresentation B S hS (fi i).hom)
    (ha : ∀ i, IsEtale B S hS (ai i).hom)
    (hsurj : ∀ x : points B S hS X.1, ∃ i, ∃ y : points B S hS (Xi i).1,
      pointsMap B S hS _ (ai i).hom y = x)
    (hb : ∀ i, IsEtale B S hS (bi i).hom)
    (w : ∀ i, ai i ≫ f = fi i ≫ bi i) (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hK : ∀ i, IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS (fi i) (hfli i) (hlfpi i)
      ((smallEtaleDerivedModulePullback B S hS (ai i)).obj K)) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hfl hlfp K := by
  refine ⟨(RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _ K).2 fun m =>
    isPseudoCoherentFrom_of_forall_etale Xi ai ha hsurj K m
      (fun i => (RingedSite.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _ _).1 (hK i).1 m),
    fun U => ?_⟩
  let P : SmallEtale B S hS X.1 → Prop := fun W => ∃ lo hi : ℤ,
    ∀ (x : GeometricPoint B S hS X.1) (_ : (etaleSitePoint B S hS X.1 x X.2).fiber.obj W),
      HasTorAmplitudeCanonical (relativeStalkRing f x)
        ((DCAG.derivedModuleFiber (etaleSitePoint B S hS X.1 x X.2)
          (inverseImageRingedSite B S hS f).O).obj ((derivedScalarRestriction B S hS f).obj K))
        lo hi
  refine ⟨fun V _ => P V, generate_mem_topology_of_forall_smallEtalePostcomp ai ha hsurj P
    (fun i V => ?_) U, fun V k ⟨lo, hi, hV⟩ => ⟨lo, hi, ?_⟩⟩
  · obtain ⟨R₀, hR₀, hR₀P⟩ :=
      exists_cover_hasTorAmplitudeCanonical_relativeStalk (fi i) (hfli i) (hlfpi i) _ (hK i) V
    refine ⟨R₀, hR₀, fun W'' m'' hm'' => ?_⟩
    obtain ⟨lo, hi, hab⟩ := hR₀P m'' hm''
    refine ⟨lo, hi, fun x q => ?_⟩
    obtain ⟨x', q', rfl⟩ := exists_geometricPoint_of_smallEtalePostcomp (ai i) (ha i) W'' x q
    exact (hasTorAmplitudeCanonical_relativeStalk_smallEtaleDerivedModulePullback_iff (ai i)
      (fi i) f (bi i) (ha i) (hb i) (w i) x' K lo hi).1 (hab x' q')
  · exact hasTorAmplitude_slice_of_forall_geometricPoint f _ V lo hi hV

/-- Let `f ∘ a = b ∘ f'` with `a` étale and surjective, `b` étale, and `f` and `f'` flat and locally
of finite presentation. If `La^* K` is `Y'`-perfect, then `K` is `Y`-perfect. -/
theorem isPerfectRelativeToCanonical_of_isEtale_of_isSurjective
    (ha : IsEtale B S hS a.hom) (hsurj : IsSurjective B S hS a.hom) (hb : IsEtale B S hS b.hom)
    (w : a ≫ f = f' ≫ b) (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hK : IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f' hfl' hlfp'
      ((smallEtaleDerivedModulePullback B S hS a).obj K)) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hfl hlfp K :=
  isPerfectRelativeToCanonical_of_forall_isEtale f hfl hlfp (Xi := fun _ : Unit => X')
    (Yi := fun _ => Y') (fun _ => a) (fun _ => f') (fun _ => b) (fun _ => hfl') (fun _ => hlfp')
    (fun _ => ha) (fun x => ⟨(), hsurj x⟩) (fun _ => hb) (fun _ => w) K (fun _ => hK)

end EtaleLocal

end AlgebraicGeometry.Space

end
