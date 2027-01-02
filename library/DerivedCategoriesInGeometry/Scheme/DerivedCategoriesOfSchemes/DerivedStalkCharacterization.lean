/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedStalkCharacterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk

/-!
# The derived stalk comparison is determined by its value on complexes with K-flat stalks

For a morphism `f : X ⟶ Y` of schemes and a point `x` the stalk of `Lf^* P` at `x` is
`P_{f(x)} ⊗ᴸ 𝒪_{X,x}`. The isomorphism is determined by its composite with the map to
`P_{f(x)} ⊗ 𝒪_{X,x}`, if this map is a monomorphism, and it is invertible if `P_{f(x)}` is K-flat.

## Main results

* `AlgebraicGeometry.isIso_derivedStalkExtensionComparison`: the map to the underived tensor product
  is invertible if `P_{f(x)}` is K-flat.
* `AlgebraicGeometry.derivedPullbackStalkIso_hom_app_eq_of_mono`: the characterization of the
  isomorphism.

## References

* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry RingedSpaceModuleAdjunction

universe u w

namespace AlgebraicGeometry

attribute [local instance] instHasDerivedCategoryRingedSpaceModules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]
  [HasDerivedCategory.{w} (ModuleCat.{u} (X.presheaf.stalk x))]
  [HasDerivedCategory.{w} (ModuleCat.{u} (Y.presheaf.stalk (f x)))]

omit [HasDerivedCategory.{w} X.Modules] in
/-- The map `P_{f(x)} ⊗ᴸ 𝒪_{X,x} ⟶ P_{f(x)} ⊗ 𝒪_{X,x}` is invertible if the complex `P_{f(x)}` over
`𝒪_{Y,f(x)}` is K-flat. -/
theorem isIso_derivedStalkExtensionComparison (P : CochainComplex Y.Modules ℤ)
    (hP : CochainComplex.KFlat
      (((DCAG.ModuleSkyscraper.modulesStalkFunctor Y (f x)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P)) :
    IsIso
      ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            (f.stalkMap x).hom).functor.map
          ((DCAG.ModuleSkyscraper.modulesStalkFunctor Y
            (f x)).mapDerivedCategoryFactors.hom.app P) ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            (f.stalkMap x).hom).comparison.app
          (((DCAG.ModuleSkyscraper.modulesStalkFunctor Y
            (f x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) := by
  have h := (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
    (f.stalkMap x).hom).comparison_isIso_of_kFlat _ hP
  infer_instance

omit [HasDerivedCategory.{w} X.Modules] in
/-- The map `P_{f(x)} ⊗ᴸ 𝒪_{X,x} ⟶ P_{f(x)} ⊗ 𝒪_{X,x}` is invertible if the complex `P` of
`𝒪_Y`-modules is K-flat. -/
theorem isIso_derivedStalkExtensionComparison_of_kFlat (P : CochainComplex Y.Modules ℤ)
    (hP : DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Y.toSheafedSpace P) :
    IsIso
      ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            (f.stalkMap x).hom).functor.map
          ((DCAG.ModuleSkyscraper.modulesStalkFunctor Y
            (f x)).mapDerivedCategoryFactors.hom.app P) ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            (f.stalkMap x).hom).comparison.app
          (((DCAG.ModuleSkyscraper.modulesStalkFunctor Y
            (f x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) :=
  isIso_derivedStalkExtensionComparison f x P (kFlat_modulesStalkFunctor (f x) P hP)

/-- If the map `P_{f(x)} ⊗ᴸ 𝒪_{X,x} ⟶ P_{f(x)} ⊗ 𝒪_{X,x}` is a monomorphism, then a map `φ` from the
stalk of `Lf^* P` to `P_{f(x)} ⊗ᴸ 𝒪_{X,x}` that satisfies the equation of
`derivedPullbackStalkIso_comp_comparison` is the isomorphism `derivedPullbackStalkIso`. -/
theorem derivedPullbackStalkIso_hom_app_eq_of_mono (P : CochainComplex Y.Modules ℤ)
    (φ : (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
          f.toLRSHom.toShHom ⋙ derivedStalkFunctor x).obj (DerivedCategory.Q.obj P) ⟶
        (derivedStalkFunctor (f x) ⋙
          (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            (f.stalkMap x).hom).functor).obj (DerivedCategory.Q.obj P))
    (hmono : Mono
      ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            (f.stalkMap x).hom).functor.map
          ((DCAG.ModuleSkyscraper.modulesStalkFunctor Y
            (f x)).mapDerivedCategoryFactors.hom.app P) ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            (f.stalkMap x).hom).comparison.app
          (((DCAG.ModuleSkyscraper.modulesStalkFunctor Y
            (f x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)))
    (hφ : φ ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            (f.stalkMap x).hom).functor.map
          ((DCAG.ModuleSkyscraper.modulesStalkFunctor Y
            (f x)).mapDerivedCategoryFactors.hom.app P) ≫
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
            (f.stalkMap x).hom).comparison.app
          (((DCAG.ModuleSkyscraper.modulesStalkFunctor Y
            (f x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) =
      (derivedStalkFunctor x).map (pullbackComparisonOnComplex f P) ≫
        (DCAG.ModuleSkyscraper.modulesStalkFunctor X x).mapDerivedCategoryFactors.hom.app
          (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (DCAG.ModuleSkyscraper.pullbackStalkIso f x).symm
            (ComplexShape.up ℤ)).hom.app P)) :
    φ = (derivedPullbackStalkIso f x).hom.app (DerivedCategory.Q.obj P) :=
  hmono.right_cancellation _ _ (hφ.trans (derivedPullbackStalkIso_comp_comparison f x P).symm)

end AlgebraicGeometry

end
