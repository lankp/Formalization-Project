/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Varieties/KunnethDegreeZeroNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.ProductNaturality
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.TransformedDiagonal.Situation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BaseChangeUnitSingle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.KunnethSchemeTorIndependent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalenceStandard
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ExtFinitenessLeray
public import Preliminaries.MoreOnAlgebra.Tor.Products
public import Preliminaries.Categories.BifunctorProdMap
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.LerayForDerivedSections
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOfSheaves.RingedSpace.KFlatResolution
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.Topology.Sheaves.PUnit
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionUnconditional
public import Preliminaries.ModulesOnSites.Sheaf.SheafifyUnitIso
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.SectionsOnASubsingletonSpace
public import Preliminaries.DerivedCategories.DerivedQCoh.DerivedEquivalence
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQuasiCoherent
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Whiskering
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarEquivalenceDerivedTensor
public import Preliminaries.MoreOnAlgebra.Tor.CanonicalTensorDerivedBifunctor
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorTransportEquivalence
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.SingleComparison
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.ComparisonToDerivedSections
public import Preliminaries.SitesAndSheaves.CechComplex
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Tactic.Abel
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Varieties.Kunneth
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleRightDerived
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorShortExact
public import Preliminaries.Injectives.DerivedCategory.DerivedLimit
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.MoreOnAlgebra.KunnethDegreeZero

/-!
# Naturality of the degree-zero Künneth map

* `RingTheory.TorProducts.cohomologyTensorProduct_naturality`: the tensoring of classes of
  [Stacks, Tag 068H] is natural in both variables, at arbitrary objects of `D(R)`. The base proves
  it at K-projective K-flat sources; every class is the image of the generator of `Hⁱ(R[-i])`
  under a morphism `R[-i] ⟶ K` ([Stacks, Tag 06XS]), and `R[-i]` is such a source.
* `AlgebraicGeometry.degreeZeroKunnethMap_naturality`: the degree-zero Künneth map
  `H⁰RΓ(X, K) ⊗ H⁰RΓ(Y, M) ⟶ H⁰RΓ(X ×_k Y, Lp^*K ⊗^𝐋 Lq^*M)` is natural in `K` and `M`.

## References

* [Stacks Project, Tag 068H](https://stacks.math.columbia.edu/tag/068H)
* [Stacks Project, Tag 06XS](https://stacks.math.columbia.edu/tag/06XS)
* [Stacks Project, Tag 0FLQ](https://stacks.math.columbia.edu/tag/0FLQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace RingTheory.TorProducts

open CochainComplex.DerivedTensor

variable {R : Type u} [CommRing R]

private abbrev singleR (n : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  (CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)

private instance projective_self : Projective (ModuleCat.of R R) := by
  have : Module.Projective R (ModuleCat.of R R) := inferInstanceAs (Module.Projective R R)
  exact ModuleCat.projective_of_categoryTheory_projective _

private theorem kFlat_singleR (n : ℤ) : (singleR (R := R) n).KFlat := by
  have h (m : ℤ) : Module.Flat R ((singleR (R := R) n).X m) := by
    by_cases hm : m = n
    · exact Module.Flat.of_linearEquiv
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) n
          (ModuleCat.of R R) m hm).toLinearEquiv
    · exact Module.Flat.of_linearEquiv
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n
          (ModuleCat.of R R) m hm).isoZero.toLinearEquiv
  exact CochainComplex.KFlat.kFlat_of_flat (singleR n) n

private instance isKProjective_singleR (n : ℤ) : (singleR (R := R) n).IsKProjective := by
  have : ∀ m : ℤ, Projective ((singleR (R := R) n).X m) := by
    intro m
    by_cases hm : m = n
    · exact Projective.of_iso
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) n
          (ModuleCat.of R R) m hm).symm inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n
        (ModuleCat.of R R) m hm).projective
  exact CochainComplex.isKProjective_of_projective (singleR n) n

/-- The generator of `Hⁿ(R[-n])`. -/
private abbrev singleGenerator (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
      (DerivedCategory.Q.obj (singleR (R := R) n)) :=
  (DerivedCategory.homologyFromSingleLinearEquiv (ModuleCat.of R R)
    (DerivedCategory.Q.obj (singleR (R := R) n)) n R (𝟙 _)).hom (1 : R)

/-- Every class in `Hⁿ(Y)` is the image of the generator of `Hⁿ(R[-n])` under a morphism. -/
private theorem exists_rep (n : ℤ) (Y : DerivedCat R)
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj Y) :
    ∃ x' : DerivedCategory.Q.obj (singleR (R := R) n) ⟶ Y,
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map x').hom
        (singleGenerator n) = x := by
  let ξ : ModuleCat.of R R ⟶ (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj Y :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  refine ⟨(DerivedCategory.homologyFromSingleLinearEquiv (ModuleCat.of R R) Y n R).symm ξ, ?_⟩
  have h := DerivedCategory.homologyFromSingleLinearEquiv_comp (ModuleCat.of R R) _ n R (𝟙 _)
    ((DerivedCategory.homologyFromSingleLinearEquiv (ModuleCat.of R R) Y n R).symm ξ)
  rw [Category.id_comp, LinearEquiv.apply_symm_apply] at h
  have h₁ := congrArg (fun φ => φ.hom (1 : R)) h
  simp only [ξ, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul,
    ModuleCat.hom_comp, LinearMap.comp_apply] at h₁
  exact h₁.symm

/-- **The tensoring of classes of [Stacks, Tag 068H] is natural in both variables.** -/
theorem cohomologyTensorProduct_naturality {K K' L L' : DerivedCat R} (u : K ⟶ K') (v : L ⟶ L')
    (i j : ℤ) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map u ⊗ₘ
          (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).map v) ≫
        (cohomologyTensorProduct K' L' i j).map =
      (cohomologyTensorProduct K L i j).map ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
          (((canonicalDerivedTensorProductFunctor R).map u).app L ≫
            ((canonicalDerivedTensorProductFunctor R).obj K').map v) := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  obtain ⟨x', rfl⟩ := exists_rep i K x
  obtain ⟨y', rfl⟩ := exists_rep j L y
  have N1 := cohomologyTensorProduct_naturality_of_isKProjective (singleR i) (singleR j)
    (kFlat_singleR i) (kFlat_singleR j) x' y' i j
  have N2 := cohomologyTensorProduct_naturality_of_isKProjective (singleR i) (singleR j)
    (kFlat_singleR i) (kFlat_singleR j) (x' ≫ u) (y' ≫ v) i j
  have hT : ((canonicalDerivedTensorProductFunctor R).map (x' ≫ u)).app
        (DerivedCategory.Q.obj (singleR j)) ≫
        ((canonicalDerivedTensorProductFunctor R).obj K').map (y' ≫ v) =
      (((canonicalDerivedTensorProductFunctor R).map x').app (DerivedCategory.Q.obj (singleR j)) ≫
        ((canonicalDerivedTensorProductFunctor R).obj K).map y') ≫
      (((canonicalDerivedTensorProductFunctor R).map u).app L ≫
        ((canonicalDerivedTensorProductFunctor R).obj K').map v) := by
    simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rw [← NatTrans.naturality_assoc]
  have hmor : ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map x' ⊗ₘ
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).map y') ≫
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map u ⊗ₘ
          (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).map v) ≫
        (cohomologyTensorProduct K' L' i j).map =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map x' ⊗ₘ
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) j).map y') ≫
      (cohomologyTensorProduct K L i j).map ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (i + j)).map
          (((canonicalDerivedTensorProductFunctor R).map u).app L ≫
            ((canonicalDerivedTensorProductFunctor R).obj K').map v) := by
    rw [tensorHom_comp_tensorHom_assoc, ← Functor.map_comp, ← Functor.map_comp, N2, hT,
      Functor.map_comp, reassoc_of% N1]
  exact congrArg (fun φ => φ.hom (singleGenerator i ⊗ₜ singleGenerator j)) hmor

end RingTheory.TorProducts
