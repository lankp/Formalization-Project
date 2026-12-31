/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/WeightedTrace/WeightedTraceDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Approximation.OpenSubscheme
public import Mathlib.Algebra.Category.Grp.Subobject
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Generator.Sheaf
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Preliminaries.Categories.Localization.NatTransMapDerivedCategory
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.EndActionLift
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import Preliminaries.SitesAndSheaves.SheafComposeColimits
public import Preliminaries.Topology.Compact.LocallyQuasiCompact
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import SchemeTheory.EtaleCohomology.EnoughGeometricPoints
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.DescentFullyFaithful
public import SchemeTheory.EtaleMorphismsOfSchemes.SmallEtaleSheafification
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.PurelyInseparableDecomposition
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers
public import SchemeTheory.TopologiesOnSchemes.Etale.JointlySurjectiveSieves
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall
public import SchemeTheory.Varieties.Defs.Dimension.SpecializationTrdeg

/-!
# Natural transformations of exact functors on derived categories

## Main results

* `CategoryTheory.NatTrans.mapDerivedCategory_whiskerRight`,
  `CategoryTheory.NatTrans.mapDerivedCategory_whiskerLeft`: the transformation on derived categories
  of a composition with an exact functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

universe w₁ w₂ w₃

variable {C₁ : Type*} [Category* C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  {C₃ : Type*} [Category* C₃] [Abelian C₃] [HasDerivedCategory.{w₃} C₃]

/-- Let `η : F ⟶ G` be a natural transformation of exact functors and `H` an exact functor. The
functor to derived categories takes `H ∘ η` to the composition of those of `H` and `η`. -/
theorem NatTrans.mapDerivedCategory_whiskerRight
    (F G : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (η : F ⟶ G)
    (H : C₂ ⥤ C₃) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso F H).inv ≫
        NatTrans.mapDerivedCategory (Functor.whiskerRight η H) =
      Functor.whiskerRight (NatTrans.mapDerivedCategory η) H.mapDerivedCategory ≫
        (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso G H).inv := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) fun P ↦ ?_
  have key : (NatTrans.mapHomologicalComplex (Functor.whiskerRight η H)
        (ComplexShape.up ℤ)).app P =
      (H.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app P) := rfl
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app]
  rw [DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso_inv_app_Q,
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso_inv_app_Q,
    NatTrans.mapDerivedCategory_app_Q_obj, NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, CategoryTheory.Functor.map_comp, key]
  rw [← CategoryTheory.Functor.map_comp_assoc H.mapDerivedCategory
      (G.mapDerivedCategoryFactors.inv.app P) (G.mapDerivedCategoryFactors.hom.app P),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    H.mapDerivedCategoryFactors_hom_naturality_assoc]

/-- Let `η : F ⟶ G` be a natural transformation of exact functors and `H` an exact functor. The
functor to derived categories takes `η ∘ H` to the composition of those of `η` and `H`. -/
theorem NatTrans.mapDerivedCategory_whiskerLeft
    (H : C₁ ⥤ C₂) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (F G : C₂ ⥤ C₃) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (η : F ⟶ G) :
    (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso H F).inv ≫
        NatTrans.mapDerivedCategory (Functor.whiskerLeft H η) =
      Functor.whiskerLeft H.mapDerivedCategory (NatTrans.mapDerivedCategory η) ≫
        (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso H G).inv := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) fun P ↦ ?_
  have key : (NatTrans.mapHomologicalComplex (Functor.whiskerLeft H η)
        (ComplexShape.up ℤ)).app P =
      (NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app
        ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) := rfl
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  rw [DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso_inv_app_Q,
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso_inv_app_Q,
    NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, key]
  rw [NatTrans.mapDerivedCategory_app_comp_assoc
    (Z := H.mapDerivedCategory.obj (DerivedCategory.Q.obj P)) η
    (H.mapDerivedCategoryFactors.hom.app P)]
  simp only [Iso.inv_hom_id_app_assoc]

end CategoryTheory

namespace AlgebraicGeometry.SmallEtale

universe u

/-- Presheaves of `Λ`-modules on the small étale site have a sheafification, for a ring in the
universe of the schemes. -/
instance hasSheafify_moduleSheaf_ofTypeU (B : BigEtaleSite.{u}) (S : B.Scheme)
    (Λ : Type u) [Ring Λ] :
    HasSheafify (SmallEtale.topology B S.obj S.property) (ModuleCat.{u + 1} Λ) :=
  hasSheafify_moduleSheaf.{u, u + 1, u} B S Λ

end AlgebraicGeometry.SmallEtale
