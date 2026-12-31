/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPullback.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkNatTrans
import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat

/-!
# The cohomology sheaves of a derived pullback

The canonical map $f^*H^m(M) \to H^m(\mathbf{L}f^*M)$ is an isomorphism at the points at which `f`
is flat.

## Main results

* `DCAG.Duality.isIso_stalk_cohomologyPullbackMap`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The characterization of the canonical map on complexes. -/
theorem cohomologyPullbackMap_app_Q (m : ℤ) (P : CochainComplex Y.Modules ℤ) :
    (cohomologyPullbackMap f m).app (DerivedCategory.Q.obj P) ≫
        (DerivedCategory.homologyFunctor X.Modules m).map ((derivedPullbackCounit f).app P) ≫
          (DerivedCategory.homologyFunctorFactors X.Modules m).hom.app _ =
      (Scheme.Modules.pullback f).map
        ((DerivedCategory.homologyFunctorFactors Y.Modules m).hom.app P) ≫
          (homologyMapPullback f m).app P :=
  (existsUnique_cohomologyPullbackMap f m).choose_spec.1 P

/-- Every object of the derived category is given by a K-flat complex. -/
theorem exists_kFlat_iso (M : DerivedCategory Y.Modules) : ∃ P : CochainComplex Y.Modules ℤ,
    DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Y.toSheafedSpace P ∧
      Nonempty (DerivedCategory.Q.obj P ≅ M) := by
  obtain ⟨P, s, hP, -, hs, -⟩ :=
    DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution Y.toSheafedSpace
      (DerivedCategory.Q.objPreimage M)
  let s' : (P : CochainComplex Y.Modules ℤ) ⟶ DerivedCategory.Q.objPreimage M := s
  have : IsIso (DerivedCategory.Q.map s') :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso Y.Modules _) s' hs
  exact ⟨P, hP, ⟨@asIso _ _ _ _ _ this ≪≫ DerivedCategory.Q.objObjPreimageIso M⟩⟩

/-- If the map of local rings at `x` is flat, then the map $f^*H^m(P) \to H^m(f^*P)$ is an
isomorphism at `x`. -/
theorem isIso_stalk_homologyMapPullback (m : ℤ) (x : X) (hf : (f.stalkMap x).hom.Flat)
    (P : CochainComplex Y.Modules ℤ) :
    IsIso ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).map
      ((homologyMapPullback f m).app P)) := by
  let E := ModuleCat.extendScalars.{u, u, u} (f.stalkMap x).hom
  have : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj (f.stalkMap x).hom).isLeftAdjoint
  have : PreservesFiniteLimits E := ModuleCat.extendScalars_preservesFiniteLimits_of_flat' _ hf
  have : E.Additive := CategoryTheory.rightExactFunctor_le_additiveFunctor _ _ _
    (by change PreservesFiniteColimits E; infer_instance)
  have h₂ := (DCAG.ModuleSkyscraper.modulesStalkFunctor X
    x).isIso_homologyComparison_of_preservesFiniteLimits_rightExactHomologyComparison
      (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) m
  have h₃ := (DCAG.ModuleSkyscraper.modulesStalkFunctor Y (f x) ⋙
    E).isIso_homologyComparison_of_preservesFiniteLimits_rightExactHomologyComparison P m
  exact (Functor.isIso_map_homologyComparison_iff_leftExactHomologyComparison _ _ _
    (DCAG.ModuleSkyscraper.pullbackStalkIso f x).symm P m).2 h₃

/-- If the map of local rings at `x` is flat, then the map $f^*H^m(M) \to H^m(\mathbf{L}f^*M)$ is an
isomorphism at `x`. -/
theorem isIso_stalk_cohomologyPullbackMap (m : ℤ) (x : X) (hf : (f.stalkMap x).hom.Flat)
    (M : DerivedCategory Y.Modules) :
    IsIso ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).map
      ((cohomologyPullbackMap f m).app M)) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := exists_kFlat_iso M
  let S := DCAG.ModuleSkyscraper.modulesStalkFunctor X x
  refine (NatTrans.isIso_app_iff_of_iso
    (Functor.whiskerRight (cohomologyPullbackMap f m) S) e).1 ?_
  have h := isIso_derivedPullbackCounit_app f hP
  have h1 := ((DerivedCategory.homologyFunctor X.Modules m).mapIso (@asIso _ _ _ _ _ h)).isIso_hom
  have h2 : IsIso ((DerivedCategory.homologyFunctor X.Modules m).map
      ((derivedPullbackCounit f).app P) ≫
        (DerivedCategory.homologyFunctorFactors X.Modules m).hom.app _) :=
    IsIso.comp_isIso' h1 inferInstance
  have h3 := isIso_stalk_homologyMapPullback f m x hf P
  have h4 := (S.map_comp _ _).symm.trans
    ((congrArg S.map (cohomologyPullbackMap_app_Q f m P)).trans (S.map_comp _ _))
  have h5 : IsIso (S.map ((cohomologyPullbackMap f m).app (DerivedCategory.Q.obj P)) ≫
      S.map ((DerivedCategory.homologyFunctor X.Modules m).map ((derivedPullbackCounit f).app P) ≫
          (DerivedCategory.homologyFunctorFactors X.Modules m).hom.app _)) := by
    rw [h4]
    exact IsIso.comp_isIso' inferInstance h3
  have h6 := (S.mapIso (@asIso _ _ _ _ _ h2)).isIso_hom
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h6 h5

end DCAG.Duality
