/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.Categories.CechReindex
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.InjectiveVanishing
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.SurjectiveOnSections
public import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImageAffine.BasisVanishing
public import Preliminaries.CohomologyOfSheaves.NormInvertible.Generators
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOfSheaves.SectionsExact.LongExactSequence
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongACoefficientFunctor
public import Preliminaries.CohomologyOnSites.Cech.ComplexAlongAFunctor
public import Preliminaries.CohomologyOnSites.Cech.ComplexMapOfARefinement
public import Preliminaries.CohomologyOnSites.Cech.VanishingOnCofinalCoverings
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.RestrictionAlongAFunctorOfSites
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.WeakSerreAcrossTopologies
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Blowup.ReesGrading
public import Preliminaries.CommutativeAlgebra.Category.Ring.UnitsFunctor
public import Preliminaries.CommutativeAlgebra.CechAcyclicity
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import Preliminaries.CommutativeAlgebra.DirectSum.ExternalGrading
public import Preliminaries.CommutativeAlgebra.Etale.FinitelyPresentable
public import Preliminaries.CommutativeAlgebra.GradedSections.Avoidance
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.Basic
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.Construction
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.FinitePrimeAvoidance
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.IntegralClosure.DedekindDomain
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.ModuleLimits.MapDescent
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.Functors.MapDerivedCategoryModel
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.DerivedCategories.RightDerivedCoEdge
public import Preliminaries.DerivedCategories.RightDerivedDeltaEpi
public import Preliminaries.Fields.Flat.FaithfullyFlat.Basic
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Preliminaries.ModulesOnSites.CartesianSheafCondition
public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardAlongDenseSubsite
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
public import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.StrictlyHenselianFiniteAlgebras
public import Preliminaries.MoreOnAlgebra.FibreProduct
public import Preliminaries.MoreOnAlgebra.FibreProduct.Localization
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.MoreOnAlgebra.MilnorPatching.Relative
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Module
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.FormallyUnramified
public import Preliminaries.SetTheory.Affine
public import Preliminaries.SetTheory.Coverings
public import Preliminaries.SetTheory.CutoffLimits
public import Preliminaries.SetTheory.GlobalSections
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationCokernel
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeColimit
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.Generators.TensorGloballyGenerated
public import Preliminaries.SheavesOfModules.GradedSectionRing.Basic
public import Preliminaries.SheavesOfModules.HigherDirectImageCoherent.Basic
public import Preliminaries.SheavesOfModules.InvertibleDual.Evaluation
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.InvertibleRankOneIff.Basic
public import Preliminaries.SheavesOfModules.NonvanishingPullback.StalkBridge
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.SheavesOfModules.PullbackInvertible.RingedSpace
public import Preliminaries.SheavesOfModules.PullbackSections.Nonvanishing
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Preliminaries.SheavesOfModules.ResolutionsAndBounds.BiproductQuasicoherent
public import Preliminaries.SheavesOfModules.SectionRingGeometric.GlobalSections
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.SheavesOfModules.TensorPowerAssoc.Basic
public import Preliminaries.SheavesOfModules.TensorProductSections
public import Preliminaries.SheavesOnSpaces.Glueing.AlgebraicStructure
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.SimplicialMethods.ConstantCofaceMapComplex
public import Preliminaries.SimplicialMethods.SimplicialObject.CechConerve
public import Preliminaries.SitesAndSheaves.Continuous.CoveringPullbacks
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Descent.SingletonCoalgebra
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.SitesAndSheaves.SlicePost.Continuous
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismComp
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import Preliminaries.Topology.Dimension.DimensionFunctionDifference
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import Preliminaries.Topology.OpensMapFinal

/-!
# Exact functors and cohomology in the derived category, on cocycles

For an exact functor $F$ between abelian categories, the isomorphism $H^n(F(K)) \cong F(H^n(K))$ in
the derived category (`CategoryTheory.Functor.mapDerivedCategoryHomologyIso`) is described on a
complex
representing $K$.

## Main definitions

* `DCAG.Homology.cyclesCompIso`: the cocycles of $G(F(M))$ for $F$ exact and $G$ left exact.

## Main results

* `DerivedCategoryB.mapDerivedCategoryHomologyIso_hom_app_Q`: the isomorphism at the class of a
  complex.
* `DerivedCategoryB.homologyπ_comp_mapDerivedCategoryHomologyIso`: the isomorphism on the classes
  of cocycles.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace DerivedCategoryB

open DCAG.Homology

/-- The pasting of the squares used for the comparison on cocycles. -/
private lemma comp_eq_of_squares {D₁ D₂ : Type*} [Category D₁] [Category D₂] (H : D₁ ⥤ D₂)
    {a b c d e k : D₂} {p q r : D₁} {x : a ⟶ b}
    {y : b ⟶ H.obj p} {f : p ⟶ q} {f' : q ⟶ p} {g : q ⟶ r} {h : H.obj r ⟶ c}
    {y' : H.obj p ⟶ b} {i : b ⟶ d} {z : d ⟶ e} {w : e ⟶ c} {m₁ : a ⟶ k} {m₂ : k ⟶ d}
    {t : H.obj q ⟶ e} {R : k ⟶ c}
    (h₁ : H.map g ≫ h = t ≫ w) (h₂ : t = H.map f' ≫ y' ≫ i ≫ z) (hf : f ≫ f' = 𝟙 p)
    (hy : y ≫ y' = 𝟙 b) (h₃ : x ≫ i = m₁ ≫ m₂) (hR : R = m₂ ≫ z ≫ w) :
    x ≫ (y ≫ H.map (f ≫ g)) ≫ h = m₁ ≫ R := by
  simp only [H.map_comp, Category.assoc, h₁, h₂, hR]
  rw [← H.map_comp_assoc, hf, H.map_id, Category.id_comp, reassoc_of% hy, reassoc_of% h₃]

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- For an exact functor $F$, the isomorphism $H^n(F(K)) \cong F(H^n(K))$ at the class of a complex
$M$ is the isomorphism $H^n(F(M)) \cong F(H^n(M))$ on complexes. -/
theorem mapDerivedCategoryHomologyIso_hom_app_Q (n : ℤ) (M : CochainComplex C ℤ) :
    (F.mapDerivedCategoryHomologyIso n).hom.app (DerivedCategory.Q.obj M) =
      (DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategoryFactors.hom.app M) ≫
        (DerivedCategory.homologyFunctorFactors D n).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
          (exactHomologyIso F n).hom.app M ≫
            F.map ((DerivedCategory.homologyFunctorFactors C n).inv.app M) := by
  refine (Localization.liftNatTrans_app _ _ _ _ _ _ _ _).trans ?_
  simp only [Functor.mapDerivedCategoryHomologyIsoAux, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom, Category.id_comp,
    Category.comp_id, Localization.Lifting.compLeft_iso, Iso.refl_inv, NatTrans.id_app]
  rfl

/-- Let $F$ be an exact functor and $M$ a complex representing an object $K$ of the derived
category.  The composite $Z^n(F(M)) \to H^n(F(K)) \cong F(H^n(K))$ is the image under $F$ of
$Z^n(M) \to H^n(K)$. -/
theorem homologyπ_comp_mapDerivedCategoryHomologyIso (n : ℤ) {M : CochainComplex C ℤ}
    {K : DerivedCategory C} (e : DerivedCategory.Q.obj M ≅ K) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M).homologyπ n ≫
      ((DerivedCategory.homologyFunctorFactors D n).inv.app _ ≫
        (DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategoryModelIso e).hom) ≫
          (F.mapDerivedCategoryHomologyIso n).hom.app K =
      ((M.sc n).mapCyclesIso F).hom ≫ F.map (M.homologyπ n ≫
        (DerivedCategory.homologyFunctorFactors C n).inv.app M ≫
          (DerivedCategory.homologyFunctor C n).map e.hom) := by
  refine comp_eq_of_squares (DerivedCategory.homologyFunctor D n)
    ((F.mapDerivedCategoryHomologyIso n).hom.naturality e.hom)
    (mapDerivedCategoryHomologyIso_hom_app_Q F n M) (Iso.inv_hom_id_app _ _)
    (Iso.inv_hom_id_app _ _) (exactHomologyIso_hom_app_homologyπ F n M)
    ((F.map_comp _ _).trans (whisker_eq _ (F.map_comp _ _)))

end DerivedCategoryB

namespace DCAG.Homology

section Comparison

variable {B C : Type*} [Category B] [Abelian B] [Category C] [Abelian C] (E : B ⥤ C) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]

/-- The comparison of an exact functor $E$ with cohomology on the derived category, at the class of
a complex $N$, is the comparison on complexes. -/
theorem map_homologyFunctorFactors_inv_comp_derivedHomologyIso_inv [HasDerivedCategory B]
    [HasDerivedCategory C] (n : ℤ) (N : CochainComplex B ℤ) :
    E.map ((DerivedCategory.homologyFunctorFactors B n).inv.app N) ≫
        (derivedHomologyIso E n).inv.app (DerivedCategory.Q.obj N) =
      (exactHomologyIso E n).inv.app N ≫
        (DerivedCategory.homologyFunctorFactors C n).inv.app
          ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj N) ≫
        (DerivedCategory.homologyFunctor C n).map (E.mapDerivedCategoryFactors.inv.app N) := by
  simp [derivedHomologyIso]

/-- For an exact functor $E$ and a morphism of complexes $\theta : E(K) \to L$, the map
$E(H^n(K)) \cong H^n(E(K)) \to H^n(L)$ on the classes of cocycles of $K$. -/
theorem map_homologyπ_comp_exactHomologyIso_inv {K : CochainComplex B ℤ} {L : CochainComplex C ℤ}
    (θ : (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ L) (n : ℤ) :
    E.map (K.homologyπ n) ≫ (exactHomologyIso E n).inv.app K ≫
        HomologicalComplex.homologyMap θ n =
      ((K.sc n).mapCyclesIso E).inv ≫ HomologicalComplex.cyclesMap θ n ≫ L.homologyπ n :=
  (Category.assoc _ _ _).symm.trans
    ((eq_whisker (map_homologyπ_exactHomologyIso_inv_app E n K) _).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ (HomologicalComplex.homologyπ_naturality θ n))))

end Comparison

open DCAG.Cohomology.RightDerivedCoEdge

variable {B C D : Type*} [Category B] [Abelian B] [Category C] [Abelian C] [Category D] [Abelian D]
  (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]

/-- For an exact functor $F$, a left exact functor $G$ and a complex $M$, the isomorphism
$Z^q(G(F(M))) \cong G(F(Z^q(M)))$. -/
def cyclesCompIso (M : CochainComplex B ℤ) (q : ℤ) :
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).cycles q ≅ (F ⋙ G).obj (M.cycles q) :=
  (mapCyclesIso G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) q).symm ≪≫
    G.mapIso ((M.sc q).mapCyclesIso F)

/-- The isomorphism `cyclesCompIso` is $Z^q(G(F(M))) \cong G(Z^q(F(M))) \cong G(F(Z^q(M)))$. -/
theorem cyclesCompIso_hom (M : CochainComplex B ℤ) (q : ℤ) :
    (cyclesCompIso F G M q).hom =
      (mapCyclesIso G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) q).inv ≫
        G.map ((M.sc q).mapCyclesIso F).hom :=
  rfl

/-- The isomorphism `cyclesCompIso` is compatible with the inclusion of cocycles. -/
theorem cyclesCompIso_hom_comp_map_iCycles (M : CochainComplex B ℤ) (q : ℤ) :
    (cyclesCompIso F G M q).hom ≫ (F ⋙ G).map (M.iCycles q) =
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).iCycles q := by
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_)
  refine (G.map_comp _ _).symm.trans ?_
  refine (congrArg G.map ((M.sc q).mapCyclesIso_hom_iCycles F)).trans ?_
  exact ((eq_whisker
    (mapCyclesIso_hom G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) q) _).trans
    (mapCycles_i G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) q)).symm

end DCAG.Homology
