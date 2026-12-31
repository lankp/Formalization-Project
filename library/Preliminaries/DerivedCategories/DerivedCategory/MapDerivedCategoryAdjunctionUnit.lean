/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryAdjunctionUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Comma.Over.EssentiallySmall
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.GenerationCriteria
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryFactorshQuotient
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.ModulesOnSites.Sites.Cocontinuous.LowerShriekExactness
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Topologies.Etale
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Preliminaries.Topology.Separation.IsolatedPoint
public import SchemeTheory.EtaleCohomology.DerivedEtale
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# The unit of the adjunction between the derived categories, on the homotopy category

An adjunction `F ⊣ G` of exact additive functors between abelian categories induces an adjunction
between the derived categories (`CategoryTheory.Adjunction.mapDerivedCategory`) and one between the
homotopy categories of complexes.

## Main results

* `CategoryTheory.mapDerivedCategoryAdjunction_unit_app_Qh`: the unit of the first is the image of
  the unit of the second.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w₁ w₂ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Adjunction

section Chase

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒟 : Type u₂} [Category.{v₂} 𝒟]

/-- An identity between compositions, used to compare the units of two adjunctions. -/
private theorem unitChase (Ψ : 𝒞 ⥤ 𝒟) (Φ : 𝒟 ⥤ 𝒞) {X Y N N' : 𝒞} {M W : 𝒟}
    (t : X ⟶ Y) (v : X ⟶ Φ.obj (Ψ.obj X)) (u : Y ⟶ N) (b : N ⟶ Φ.obj M)
    (a : Ψ.obj Y ⟶ M) (a' : M ⟶ Ψ.obj Y) (c : M ⟶ W) (e : N' ⟶ N) (e' : N ⟶ N')
    (hv : v ≫ Φ.map (Ψ.map t) = t ≫ u ≫ b ≫ Φ.map a')
    (ha : a' ≫ a = 𝟙 M) (he : e' ≫ e = 𝟙 N) :
    v ≫ Φ.map (Ψ.map t ≫ a ≫ c) = (t ≫ u ≫ e') ≫ e ≫ b ≫ Φ.map c := by
  rw [Φ.map_comp, Φ.map_comp, ← Category.assoc v, hv]
  simp only [Category.assoc]
  rw [← Category.assoc (Φ.map a') (Φ.map a), ← Φ.map_comp, ha, Φ.map_id, Category.id_comp,
    ← Category.assoc e' e, he, Category.id_comp]

end Chase

end CategoryTheory.Adjunction

namespace CategoryTheory

section

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The statement of `mapDerivedCategoryAdjunction_unit_app_Qh` at the class of a complex `K`. -/
private theorem mapDerivedCategoryAdjunction_unit_app_Qh_quotient_obj (adj : F ⊣ G)
    (K : CochainComplex A ℤ) :
    adj.mapDerivedCategory.unit.app
          (DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) =
      DerivedCategory.Qh.map
          ((Adjunction.mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).unit.app
            ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) ≫
        G.mapDerivedCategoryFactorsh.inv.app
          ((HomotopyCategory.quotient B (ComplexShape.up ℤ)).obj
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
  have hunit : DerivedCategory.Qh.map
        ((Adjunction.mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).unit.app
          ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ)).app K)) := rfl
  have hv : adj.mapDerivedCategory.unit.app
          (DerivedCategory.Qh.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) ≫
        G.mapDerivedCategory.map
          (F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso A).hom.app K)) =
      (DerivedCategory.quotientCompQhIso A).hom.app K ≫
        DerivedCategory.Q.map
            ((NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ)).app K) ≫
          G.mapDerivedCategoryFactors.inv.app
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
            G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app K) := by
    rw [← mapDerivedCategoryAdjunction_unit_app_Q adj K]
    exact (adj.mapDerivedCategory.unit.naturality
      ((DerivedCategory.quotientCompQhIso A).hom.app K)).symm
  rw [← Functor.mapDerivedCategoryFactorsh_hom_app_quotient_obj F K, hunit,
    Functor.Qh_map_quotient_map,
    ← Functor.mapDerivedCategoryFactorsh_inv_app_quotient_obj G
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)]
  exact Adjunction.unitChase F.mapDerivedCategory G.mapDerivedCategory _ _ _ _ _ _ _ _ _ hv
    (F.mapDerivedCategoryFactors.inv_hom_id_app K)
    ((DerivedCategory.quotientCompQhIso A).inv_hom_id_app _)

/-- Let `F ⊣ G` be an adjunction of exact additive functors. The unit of the adjunction between the
derived categories, at the image of an object `M` of the homotopy category, is the image of the unit
of the adjunction between the homotopy categories. -/
theorem mapDerivedCategoryAdjunction_unit_app_Qh (adj : F ⊣ G)
    (M : HomotopyCategory A (ComplexShape.up ℤ)) :
    adj.mapDerivedCategory.unit.app (DerivedCategory.Qh.obj M) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactorsh.hom.app M) =
      DerivedCategory.Qh.map
          ((Adjunction.mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)).unit.app M) ≫
        G.mapDerivedCategoryFactorsh.inv.app
          ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj M) :=
  mapDerivedCategoryAdjunction_unit_app_Qh_quotient_obj adj M.as

end

end CategoryTheory

end
