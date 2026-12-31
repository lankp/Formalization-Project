/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/ExtensionByZeroCounitTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Approximation.OpenSubscheme
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.Categories.Localization.NatTransMapDerivedCategory
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChangeDerived
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic

/-!
# Natural transformations of exact functors on derived categories

An exact functor `F` induces functors on homotopy categories and on derived categories. The
isomorphism of `D(F)` on complexes with `K(F)` is compatible with natural transformations.

## Main results

* `CategoryTheory.Functor.mapDerivedCategoryIdIso_hom_app_Qh`: the case of the identity functor.
* `CategoryTheory.NatTrans.mapDerivedCategory_factorsh_hom`: the compatibility with a natural
  transformation.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction ExtensionByZeroModules

namespace CategoryTheory

universe v₁ v₂ u₁ u₂ w₁ w₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]

/-! ### The derived form of a transformation on the image of the homotopy category -/

/-- On the class of a complex, the isomorphism of the functor induced by `𝟭 C` on the derived
category with the identity is the one for homotopy categories. -/
theorem Functor.mapDerivedCategoryIdIso_hom_app_Qh
    (M : HomotopyCategory C (ComplexShape.up ℤ)) :
    (Functor.mapDerivedCategoryIdIso C).hom.app (DerivedCategory.Qh.obj M) =
      (𝟭 C).mapDerivedCategoryFactorsh.hom.app M ≫
        DerivedCategory.Qh.map
          ((Functor.mapHomotopyCategoryIdIso C (ComplexShape.up ℤ)).hom.app M) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective M
  have h := ((Functor.mapDerivedCategoryIdIso C).hom.naturality
    ((DerivedCategory.quotientCompQhIso C).hom.app K))
  rw [← cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app K)]
  dsimp at h ⊢
  rw [← h, Functor.mapDerivedCategoryIdIso_hom_app, Functor.mapDerivedCategoryFactorsh_hom_app]
  have hq : ((𝟭 C).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K ≫
      (Functor.mapHomotopyCategoryIdIso C (ComplexShape.up ℤ)).hom.app
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        ((Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).hom.app K) :=
    Category.id_comp _
  simp only [Category.assoc, ← Functor.map_comp, hq,
    ← DerivedCategory.quotientCompQhIso_inv_naturality_assoc]
  simp

section

variable {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Let `η : F ⟶ G` be a natural transformation of exact functors. On the class of a complex, the
transformation `D(η)` is the image of `K(η)`, under the isomorphisms
`Functor.mapDerivedCategoryFactorsh`. -/
theorem NatTrans.mapDerivedCategory_factorsh_hom (η : F ⟶ G)
    (M : HomotopyCategory C (ComplexShape.up ℤ)) :
    F.mapDerivedCategoryFactorsh.hom.app M ≫
        DerivedCategory.Qh.map
          ((NatTrans.mapHomotopyCategory η (ComplexShape.up ℤ)).app M) =
      (NatTrans.mapDerivedCategory η).app (DerivedCategory.Qh.obj M) ≫
        G.mapDerivedCategoryFactorsh.hom.app M := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective M
  have hfac : ∀ (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H],
      H.mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K) =
        H.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app K) ≫
          H.mapDerivedCategoryFactors.hom.app K ≫
            (DerivedCategory.quotientCompQhIso D).inv.app
              ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := fun H ↦
    (H.mapDerivedCategoryFactorsh_hom_app K).trans (congrArg (_ ≫ _ ≫ ·)
      ((congrArg (_ ≫ ·) (DerivedCategory.Qh.map_id _)).trans (Category.comp_id _)))
  have hη : (NatTrans.mapDerivedCategory η).app (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K)) ≫
      G.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app K) = _ :=
    NatTrans.mapDerivedCategory_app_Qh_comp η _
  rw [hfac F, hfac G, reassoc_of% hη]
  simp only [Category.assoc]
  exact congrArg (_ ≫ _ ≫ ·) ((DerivedCategory.quotientCompQhIso_inv_naturality
    ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app K)).symm.trans
      (congrArg (_ ≫ ·) (Iso.inv_hom_id_app_assoc G.mapDerivedCategoryFactors K _).symm))

end

end CategoryTheory

universe u

end
