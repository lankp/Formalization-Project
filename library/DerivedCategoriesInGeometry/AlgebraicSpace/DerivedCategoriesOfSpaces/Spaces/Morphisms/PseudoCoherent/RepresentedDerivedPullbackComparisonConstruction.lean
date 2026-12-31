/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/RepresentedDerivedPullbackComparisonConstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductPullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartRespectsIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartSquares
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationCancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ValuativeCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSchemeStructureSharp
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
public import SchemeTheory.Descent.EtaleLocal.Properties
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ExtensionByZero.DerivedBaseChange

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedDerivedPullback

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedDerivedPullbackQuasicoherent
public import Preliminaries.Categories.Localization.ExactDerivedComparison

/-!
# The derived pullbacks of the Zariski and the small étale sites

Let `r : T' ⟶ T` be a morphism of schemes and `ε` the morphisms from the small étale to the Zariski
sites. The derived pullback along `r` commutes with `ε^*`.

## Main definitions

* `AlgebraicGeometry.Space.representedAssociatedModulePullbackModulesIso`: the pullbacks of modules
  commute with `ε^*`.
* `AlgebraicGeometry.Space.representedDerivedPullbackComparisonIso`: the derived pullbacks commute
  with `ε^*`.

## References

* [Stacks Project, Tag 0DKV](https://stacks.math.columbia.edu/tag/0DKV)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03LC](https://stacks.math.columbia.edu/tag/03LC)
* [Stacks Project, Tag 06YF](https://stacks.math.columbia.edu/tag/06YF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 6000] preadditiveSmallEtaleModules

attribute [local instance]
  _root_.AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The functors on modules -/

/-- The functor `ε^*` from the modules on a scheme to those on its small étale site. -/
abbrev zariskiRepresentedAssociatedModule (T : BigFppfOver B S hS) :
    SheafOfModules.{u} (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace) ⥤
      SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
        ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩) :=
  representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T)

/-- The functor `ε^*` is additive. -/
instance additive_zariskiRepresentedAssociatedModule (T : BigFppfOver B S hS) :
    (zariskiRepresentedAssociatedModule B S hS T).Additive :=
  additive_representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T)

/-- The pullback of modules on schemes along a morphism of the site. -/
abbrev zariskiModulePullback {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    SheafOfModules.{u} (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace) ⥤
      SheafOfModules.{u}
        (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T').toRingedSpace) :=
  RingedSpaceModuleAdjunction.modulePullback ((BigFppfOver.toScheme B S hS).map g).toLRSHom.toShHom

/-- The pullback of modules on schemes is additive. -/
instance additive_zariskiModulePullback {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    (zariskiModulePullback B S hS g).Additive :=
  RingedSpaceModuleAdjunction.modulePullback_additive _

/-- The pullback of modules along the morphism of small étale ringed topoi of a morphism of schemes.
-/
abbrev representedPullbackModules {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
        ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩) ⥤
      SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
        ⟨yoneda.obj T', isAlgebraicSpace_yoneda B S hS T'⟩) :=
  (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g)).toModulesHom.pullbackModules

/-- The pullback of modules on small étale ringed topoi is additive. -/
instance additive_representedPullbackModules {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    (representedPullbackModules B S hS g).Additive :=
  pullbackModules_smallEtaleRingedToposHom_additive B S hS (representedSpaceMap B S hS g)

/-! ### The functor `ε^*` on homotopy categories -/

/-- The functor `ε^*` on homotopy categories of complexes. -/
abbrev representedAssociatedModuleHomotopy (T : BigFppfOver B S hS) :
    HomotopyCategory (SheafOfModules.{u}
      (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace))
        (ComplexShape.up ℤ) ⥤
      HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
        ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩)) (ComplexShape.up ℤ) :=
  (zariskiRepresentedAssociatedModule B S hS T).mapHomotopyCategory (ComplexShape.up ℤ)

/-- The functor `ε^*` on derived categories is given by `ε^*` on complexes. -/
def zariskiEtaleDerivedFactors (T : BigFppfOver B S hS) :
    DerivedCategory.Qh ⋙ zariskiEtaleDerived B S hS T ≅
      representedAssociatedModuleHomotopy B S hS T ⋙ DerivedCategory.Qh :=
  (representedAssociatedModule B S hS T
    (isAlgebraicSpace_yoneda B S hS T)).mapDerivedCategoryFactorsh

/-! ### The underived identification -/

variable {B S hS}

/-- For a morphism of schemes, the functor `ε^*` followed by the pullback on small étale sites is
the pullback on schemes followed by `ε^*`. -/
def representedAssociatedModulePullbackModulesIso {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    zariskiRepresentedAssociatedModule B S hS T ⋙ representedPullbackModules B S hS g ≅
      zariskiModulePullback B S hS g ⋙ zariskiRepresentedAssociatedModule B S hS T' :=
  Functor.isoWhiskerLeft (representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T))
      (eqToIso (pullbackModules_eq_modulePullback B S hS (representedSpaceMap B S hS g))) ≪≫
    representedAssociatedModulePullbackFunctorIso B S hS g ≪≫
    Functor.isoWhiskerRight
      (DCAG.ProjectiveBundleQuotients.pullbackIso ((BigFppfOver.toScheme B S hS).map g))
      (representedAssociatedModule B S hS T' (isAlgebraicSpace_yoneda B S hS T'))

/-- The isomorphism `representedAssociatedModulePullbackModulesIso` on homotopy categories of
complexes. -/
def representedAssociatedModulePullbackHomotopyIso {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    representedAssociatedModuleHomotopy B S hS T ⋙
        smallEtaleModulePullbackMapHomotopy (representedSpaceMap B S hS g) ≅
      schemeModulePullbackHomotopy ((BigFppfOver.toScheme B S hS).map g) ⋙
        representedAssociatedModuleHomotopy B S hS T' :=
  Functor.mapHomotopyCategoryCompIso (Iso.refl _) (ComplexShape.up ℤ) ≪≫
    DCAG.Homology.mapHomotopyCategoryIso (representedAssociatedModulePullbackModulesIso g)
      (ComplexShape.up ℤ) ≪≫
    (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (ComplexShape.up ℤ)).symm

/-! ### The resolving class -/

variable (B S hS) in
/-- The K-flat complexes with flat terms of modules on a scheme. -/
def zariskiKFlatFlatComplexes (T : BigFppfOver B S hS) :
    ObjectProperty (HomotopyCategory (SheafOfModules.{u}
      (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace))
        (ComplexShape.up ℤ)) :=
  fun M ↦ DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex
      ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace M.as ∧
    ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u}
      (O := ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace.sheaf) (M.as.X i)

/-- Every complex of modules on a scheme has a resolution by a K-flat complex with flat terms. -/
theorem zariskiKFlatFlatComplexes_resolves (T : BigFppfOver B S hS)
    (M : HomotopyCategory (SheafOfModules.{u}
      (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace))
        (ComplexShape.up ℤ)) :
    ∃ (N : HomotopyCategory (SheafOfModules.{u}
      (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace))
        (ComplexShape.up ℤ)) (_ : zariskiKFlatFlatComplexes B S hS T N) (s : N ⟶ M),
      HomotopyCategory.quasiIso _ _ s := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective M
  obtain ⟨N, s, hN, hNf, hs, -⟩ :=
    DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution
      ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace K
  exact ⟨(HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj N, ⟨hN, hNf⟩,
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s,
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hs⟩

/-- The pullback of a quasi-isomorphism of K-flat complexes with flat terms is a quasi-isomorphism.
-/
theorem zariskiKFlatFlatComplexes_inverts {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
    {M N : HomotopyCategory (SheafOfModules.{u}
      (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace))
        (ComplexShape.up ℤ)} (s : M ⟶ N) (hs : HomotopyCategory.quasiIso _ _ s)
    (hM : zariskiKFlatFlatComplexes B S hS T M) (hN : zariskiKFlatFlatComplexes B S hS T N) :
    IsIso ((schemeModulePullbackHomotopy ((BigFppfOver.toScheme B S hS).map g) ⋙
      DerivedCategory.Qh).map s) :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackInvertsQuasiIso_isKFlat
    ((BigFppfOver.toScheme B S hS).map g).toLRSHom.toShHom s hs hM.1 hN.1

/-- Let `K` be a K-flat complex with flat terms on a scheme. The derived pullback of `ε^* K` is its
pullback. -/
theorem isIso_smallEtaleDerivedModulePullbackComparison_representedAssociatedModuleHomotopy
    {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
    (M : HomotopyCategory (SheafOfModules.{u}
      (structureSheafRing ((BigFppfOver.toScheme B S hS).obj T).toRingedSpace))
        (ComplexShape.up ℤ)) (hM : zariskiKFlatFlatComplexes B S hS T M) :
    IsIso ((smallEtaleDerivedModulePullbackComparison' (representedSpaceMap B S hS g)).app
      ((representedAssociatedModuleHomotopy B S hS T).obj M)) := by
  have hres : DCAG.Cohomology.DerivedPullbackOfToposHom.HasResolutions
      (Y := smallEtaleRingedTopos B S hS ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩)
      (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
        (Y := smallEtaleRingedTopos B S hS ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩)) :=
    fun N ↦ by
      obtain ⟨K, hK, t, ht⟩ :=
        DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.hasResolutions_isKFlat
          (Y := smallEtaleRingedTopos B S hS ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩) N
      exact ⟨K, hK, t, ht⟩
  have hK := isKFlat_representedAssociatedModule B S hS T M.as ⟨hM.1, hM.2⟩
  exact DCAG.Cohomology.DerivedPullbackOfToposHom.isIso_derivedPullbackComparison_app
    (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g)) _ hres
    (DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackInvertsQuasiIso_isKFlat
      (smallEtaleRingedToposHom B S hS (representedSpaceMap B S hS g))) _ hK

/-- The derived pullback on schemes followed by `ε^*` is a left derived functor of the pullback of
complexes followed by `ε^*`. -/
theorem isLeftDerivedFunctor_derivedPullback_comp_zariskiEtaleDerived
    {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
        ((BigFppfOver.toScheme B S hS).map g).toLRSHom.toShHom ⋙
      zariskiEtaleDerived B S hS T').IsLeftDerivedFunctor
      ((Functor.associator DerivedCategory.Qh
          (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
            ((BigFppfOver.toScheme B S hS).map g).toLRSHom.toShHom)
          (zariskiEtaleDerived B S hS T')).inv ≫
        Functor.whiskerRight
          (schemeDerivedPullbackComparison ((BigFppfOver.toScheme B S hS).map g))
          (zariskiEtaleDerived B S hS T'))
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  Functor.isLeftDerivedFunctor_comp_of_inverts_on_resolutions
    (schemeDerivedPullbackComparison ((BigFppfOver.toScheme B S hS).map g))
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) (zariskiKFlatFlatComplexes B S hS T)
    (zariskiKFlatFlatComplexes_resolves T) (zariskiKFlatFlatComplexes_inverts g)

/-! ### The derived identification -/

/-- The map from `ε^*` followed by the derived pullback on small étale sites to the derived pullback
on schemes followed by `ε^*`. -/
def representedDerivedPullbackComparisonHom {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    zariskiEtaleDerived B S hS T ⋙
        smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g) ⟶
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
          ((BigFppfOver.toScheme B S hS).map g).toLRSHom.toShHom ⋙
        zariskiEtaleDerived B S hS T' :=
  haveI := isLeftDerivedFunctor_derivedPullback_comp_zariskiEtaleDerived g
  Functor.exactDerivedComparison (zariskiEtaleDerivedFactors B S hS T)
    (zariskiEtaleDerivedFactors B S hS T')
    (schemeDerivedPullbackComparison ((BigFppfOver.toScheme B S hS).map g))
    (smallEtaleDerivedModulePullbackComparison' (representedSpaceMap B S hS g))
    (representedAssociatedModulePullbackHomotopyIso g)
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))

/-- The map `representedDerivedPullbackComparisonHom` is an isomorphism. -/
theorem isIso_representedDerivedPullbackComparisonHom {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    IsIso (representedDerivedPullbackComparisonHom g) :=
  have := isLeftDerivedFunctor_derivedPullback_comp_zariskiEtaleDerived g
  Functor.isIso_exactDerivedComparison _ _ _ _ _ _ (zariskiKFlatFlatComplexes B S hS T)
    (zariskiKFlatFlatComplexes_resolves T) (zariskiKFlatFlatComplexes_inverts g)
    (isIso_smallEtaleDerivedModulePullbackComparison_representedAssociatedModuleHomotopy g)

/-- For a morphism of schemes, the functor `ε^*` followed by the derived pullback on small étale
sites is the derived pullback on schemes followed by `ε^*`. -/
def representedDerivedPullbackComparisonIso {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    zariskiEtaleDerived B S hS T ⋙
        smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g) ≅
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
          ((BigFppfOver.toScheme B S hS).map g).toLRSHom.toShHom ⋙
        zariskiEtaleDerived B S hS T' :=
  haveI := isIso_representedDerivedPullbackComparisonHom g
  asIso (representedDerivedPullbackComparisonHom g)

end AlgebraicGeometry.Space

end
