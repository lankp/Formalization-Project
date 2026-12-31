/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/GlobalSectionsAlongIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
public import Mathlib.RingTheory.Localization.Pi
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Preliminaries.Categories.Comma.Over.EssentiallySmall
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.CommutativeAlgebra.Etale.FinitelyPresentable
public import Preliminaries.CommutativeAlgebra.Etale.LocalStructure
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Flat.Localization
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.Basic
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.GenerationCriteria
public import Preliminaries.CommutativeAlgebra.Unramified.Properties
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sites.Cocontinuous.LowerShriekExactness
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.MoreOnAlgebra.Etale.IndEtaleFibres
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.StrictlyHenselianFiniteAlgebras
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Module
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.FormallyUnramified
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Topologies.Etale
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Preliminaries.Topology.Separation.IsolatedPoint
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Exact equivalences and derived functors

## Main definitions

* `DCAG.DerivedFunctor.mapHomotopyCategoryCompositeIdIso`,
  `DCAG.DerivedFunctor.mapDerivedCategoryCompositeIdIso`: for exact functors with composite the
  identity, the composite of their actions on the homotopy and the derived categories.

## Main results

* `DCAG.DerivedFunctor.isEquivalence_mapHomotopyCategory`,
  `DCAG.DerivedFunctor.isEquivalence_mapDerivedCategory`: an exact equivalence of abelian categories
  induces equivalences of the homotopy categories of complexes and of the derived categories.
* `DCAG.DerivedFunctor.isLeftKanExtension_comp_of_equivalence`: a left Kan extension along a functor
  remains one after transport along equivalences.

## References

* [Stacks Project, Tag 03SI](https://stacks.math.columbia.edu/tag/03SI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.DerivedFunctor

/-! ### Exact equivalences -/

/-- An isomorphism of additive functors acts as an isomorphism on the homotopy categories. -/
instance isIso_natTrans_mapHomotopyCategory {V W : Type*} [Category* V] [Preadditive V]
    [Category* W] [Preadditive W] {F G : V ⥤ W} [F.Additive] [G.Additive] (τ : F ⟶ G) [IsIso τ]
    {ι : Type*} (c : ComplexShape ι) : IsIso (NatTrans.mapHomotopyCategory τ c) := by
  refine ⟨NatTrans.mapHomotopyCategory (inv τ) c, ?_, ?_⟩ <;>
    rw [← NatTrans.mapHomotopyCategory_comp] <;> simp

section Equivalences

variable {B C : Type*} [Category* B] [Abelian B] [Category* C] [Abelian C]

/-- For additive functors `F` and `G` with `F ⋙ G` isomorphic to the identity, the action of `F` on
complexes followed by the action of `G` on homotopy categories is the quotient functor. -/
def mapHomotopyCategoryCompositeIdIso (F : B ⥤ C) (G : C ⥤ B) [F.Additive] [G.Additive]
    (e : F ⋙ G ≅ 𝟭 B) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomotopyCategory.quotient C (ComplexShape.up ℤ)) ⋙
      G.mapHomotopyCategory (ComplexShape.up ℤ) ≅
    HomotopyCategory.quotient B (ComplexShape.up ℤ) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)) _ ≪≫
    Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso _ _) _ ≪≫
      Functor.leftUnitor _

/-- The action of an additive functor on homotopy categories lifts its action on complexes. -/
instance liftingMapHomotopyCategory (F : B ⥤ C) [F.Additive] :
    Localization.Lifting (HomotopyCategory.quotient B (ComplexShape.up ℤ))
      (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (F.mapHomotopyCategory (ComplexShape.up ℤ)) :=
  ⟨F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)⟩

/-- An additive equivalence of abelian categories induces an equivalence of the homotopy categories
of complexes. -/
theorem isEquivalence_mapHomotopyCategory (F : B ⥤ C) [F.Additive] [F.IsEquivalence] :
    (F.mapHomotopyCategory (ComplexShape.up ℤ)).IsEquivalence := by
  let G := F.asEquivalence.inverse
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  exact Localization.isEquivalence
    (HomotopyCategory.quotient B (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
    (HomotopyCategory.quotient C (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences C (ComplexShape.up ℤ))
    _ (F.mapHomotopyCategory (ComplexShape.up ℤ))
    _ (G.mapHomotopyCategory (ComplexShape.up ℤ))
    (mapHomotopyCategoryCompositeIdIso F G F.asEquivalence.unitIso.symm)
    (mapHomotopyCategoryCompositeIdIso G F F.asEquivalence.counitIso)

variable [HasDerivedCategory B] [HasDerivedCategory C]

/-- For exact functors `F` and `G` with `F ⋙ G` isomorphic to the identity, the action of `F` on
complexes followed by the action of `G` on derived categories is the localization functor. -/
def mapDerivedCategoryCompositeIdIso (F : B ⥤ C) (G : C ⥤ B) [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : F ⋙ G ≅ 𝟭 B) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
      G.mapDerivedCategory ≅ DerivedCategory.Q :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)) _ ≪≫
    Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso _ _) _ ≪≫
      Functor.leftUnitor _

/-- An exact equivalence of abelian categories induces an equivalence of the derived categories. -/
theorem isEquivalence_mapDerivedCategory (F : B ⥤ C) [F.Additive] [F.IsEquivalence]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    F.mapDerivedCategory.IsEquivalence := by
  let G := F.asEquivalence.inverse
  have : G.Additive := Functor.additive_of_preserves_binary_products G
  have : PreservesFiniteLimits G := inferInstance
  have : PreservesFiniteColimits G := inferInstance
  exact Localization.isEquivalence DerivedCategory.Q
    (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    _ F.mapDerivedCategory _ G.mapDerivedCategory
    (mapDerivedCategoryCompositeIdIso F G F.asEquivalence.unitIso.symm)
    (mapDerivedCategoryCompositeIdIso G F F.asEquivalence.counitIso)

end Equivalences

/-! ### Transporting a left Kan extension along equivalences -/

section Transport

variable {C C' D D' H : Type*} [Category* C] [Category* C'] [Category* D]
  [Category* D'] [Category* H]

/-- Let `Φ : C ⥤ C'` and `G : D ⥤ D'` be equivalences with `L ⋙ G ≅ Φ ⋙ L'`. If `RF` is a left Kan
extension of `Ft` along `L'` and `Fz ≅ Φ ⋙ Ft`, then `G ⋙ RF` is a left Kan extension of `Fz` along
`L`, for the transported unit `β`. -/
theorem isLeftKanExtension_comp_of_equivalence
    {Φ : C ⥤ C'} [Φ.IsEquivalence] {L : C ⥤ D} {L' : C' ⥤ D'} {G : D ⥤ D'}
    [G.IsEquivalence] (e : L ⋙ G ≅ Φ ⋙ L') {Ft : C' ⥤ H} {Fz : C ⥤ H} {RF : D' ⥤ H}
    (αt : Ft ⟶ L' ⋙ RF) [RF.IsLeftKanExtension αt] (eF : Fz ≅ Φ ⋙ Ft)
    (β : Fz ⟶ L ⋙ (G ⋙ RF))
    (hβ : (eF.hom ≫ Functor.whiskerLeft Φ αt ≫ (Functor.associator Φ L' RF).inv) ≫
        Functor.whiskerRight e.inv RF ≫ (Functor.associator L G RF).hom = β) :
    (G ⋙ RF).IsLeftKanExtension β := by
  subst hβ
  have h1 : RF.IsLeftKanExtension
      (Functor.whiskerLeft Φ αt ≫ (Functor.associator Φ L' RF).inv) :=
    (Functor.isLeftKanExtension_iff_precomp RF Φ αt).mp ‹_›
  have h2 : RF.IsLeftKanExtension
      (eF.hom ≫ (Functor.whiskerLeft Φ αt ≫ (Functor.associator Φ L' RF).inv)) :=
    (Functor.isLeftKanExtension_iff_of_iso₂ _ _ eF.symm (Iso.refl RF) (by simp)).mp h1
  exact (Functor.isLeftKanExtension_iff_postcomp₁ G e _).mp h2

end Transport

end DCAG.DerivedFunctor

end
