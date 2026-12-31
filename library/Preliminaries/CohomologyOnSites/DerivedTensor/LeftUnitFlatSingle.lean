/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/LeftUnitFlatSingle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtLocalToGlobal
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChange
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestrictionNaturality
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ConnectivityOnABasis
public import Preliminaries.CohomologyOfSheaves.GlueingComplexes.TwoOpens
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedExtOnAnOpen
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedTensor.ConstraintNaturality
public import Preliminaries.CohomologyOnSites.DerivedTensor.FlatSingleTensor
public import Preliminaries.CohomologyOnSites.DerivedTensor.IdealActionVanishing
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensorBraiding
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensorUnitors
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# The left unit constraint of the derived tensor product on K-flat complexes

Let `(C, 𝒪)` be a ringed site and `T` a derived tensor product on it.  The left unit constraint
`𝒪[0] ⊗^L_𝒪 A ≅ A` (`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitIso`) is the
commutativity constraint followed by the unit constraint on the right.  It is natural in `A`, and at
the class of a K-flat complex it is given by the unit law of total tensor complexes.

## Main definitions

* `leftUnitTrans`: the left unit constraint as a natural transformation `𝒪[0] ⊗^L_𝒪 - ⟶ id`.

## Main results

* `leftUnitTrans_app`: the value of the transformation at an object is `leftUnitIso`.
* `leftUnitTrans_app_Q`: at the class of a K-flat complex the left unit constraint is the
  K-flat comparison followed by the exchange of the factors and the unit law of total complexes.
* `DCAG.DerivedTensor.RingedSite.tensorComplexFlipIso_totalSingleIso`: the exchange of the factors
  of a total tensor complex, with its signs, carries the identification `Tot(K ⊗ 𝒪[0]) ≅ K ⊗ 𝒪` to
  `Tot(𝒪[0] ⊗ K) ≅ 𝒪 ⊗ K`, up to the symmetry of the tensor product of modules.
* `DCAG.DerivedTensor.RingedSite.tensorComplexFlipIso_tensorComplexUnitIso`: the same with the unit
  law of modules, `Tot(𝒪[0] ⊗ K) ≅ K`.

## Implementation notes

The left unit law `DCAG.SheafOfModules.unitSheafTensorNatIso` of modules is defined as the braiding
followed by the right unit law. The two sides of `tensorComplexFlipIso_totalSingleIso` are compared
on the summands of bidegree `(0, n)`, the only nonzero ones, where the sign is `1`.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.DerivedTensor.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [hTensorAdditive : (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u} X.O).obj A).Additive]
  [∀ (K L : CochainComplex (Modules X.O) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-! ## The Koszul flip exchanges the two collapses -/

private lemma tensorComplexFlipIso_comp_totalSingleIso_hom_f (L : CochainComplex (Modules X.O) ℤ)
    (j : ℤ) :
    ((DCAG.SheafOfModules.Tensor.tensorComplexFlipIso X.O (unitComplex X) L).hom ≫
        (CochainComplex.KFlatBifunctor.totalSingleIso
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O) L
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom).f j =
      ((HomologicalComplex.mapBifunctorNatIso (unitComplex X) L (ComplexShape.up ℤ)
            (DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O)).hom.f j ≫
          (HomologicalComplex.mapBifunctorFlipIso L (unitComplex X)
            (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
            (ComplexShape.up ℤ)).hom.f j) ≫
        (CochainComplex.KFlatBifunctor.totalSingleIso
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O) L
          (_root_.SheafOfModules.unit
            (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom.f j := rfl

private lemma ιMapBifunctor_singleLeftXIso_hom_braiding (L : CochainComplex (Modules X.O) ℤ)
    (j : ℤ) (hij : (0 : ℤ) + j = j) :
    HomologicalComplex.ιMapBifunctor (unitComplex X) L
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
          (ComplexShape.up ℤ) 0 j j hij ≫
        (HomologicalComplex.singleLeftXIso (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
            (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) L j).hom ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).hom.app
            (_root_.SheafOfModules.unit
              (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).app (L.X j) =
      ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).hom.app ((unitComplex X).X 0)).app
        (L.X j) ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor X.O).obj (L.X j)).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom := by
    rw [← Category.assoc]
    exact (HomologicalComplex.singleLeftι_singleLeftXIso_hom
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) L j =≫
        ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).hom.app
          (_root_.SheafOfModules.unit
            (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).app (L.X j)).trans
      (NatTrans.congr_app ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).hom.naturality
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom) (L.X j))

/-- **The Koszul flip exchanges the single-row collapse with the single-column collapse.**  Both
sides are maps out of `Tot(𝒪[0] ⊗_𝒪 L)`, so both are determined by their restriction to each
summand, and all summands of bidegree `(i, j)` with `i ≠ 0` vanish by
`HomologicalComplex.isZero_obj_obj_single_obj_X_left`.  At the summand of bidegree `(0, n)` the
left side is the braiding at the degree-zero term of `𝒪[0]` followed by the comparison
`CochainComplex.KFlatBifunctor.ι_totalSingleIso_hom_f`, and the right side is
`HomologicalComplex.singleLeftι_singleLeftXIso_hom` followed by the braiding at `𝒪`: the two
legs of the naturality square of the tensor braiding at
`HomologicalComplex.singleObjXSelf`.  No Koszul sign appears, since `ComplexShape.σ` of
`ComplexShape.up ℤ` is `(p * q).negOnePow` and both summands touched carry an index `0`. -/
lemma tensorComplexFlipIso_totalSingleIso (L : CochainComplex (Modules X.O) ℤ) :
    (DCAG.SheafOfModules.Tensor.tensorComplexFlipIso X.O (unitComplex X) L).hom ≫
        (CochainComplex.KFlatBifunctor.totalSingleIso
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O) L
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom =
      (HomologicalComplex.mapBifunctorSingleLeftNatIso
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom.app L ≫
        ((NatIso.mapHomologicalComplex
            ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).app
              (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
            (ComplexShape.up ℤ)).app L).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  by_cases hi : i = 0
  · subst hi
    obtain rfl : j = n := by simpa using hij
    have hright : (((HomologicalComplex.mapBifunctorSingleLeftNatIso
              (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
              (_root_.SheafOfModules.unit
                (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom.app L) ≫
            ((NatIso.mapHomologicalComplex
              ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).app
                (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
              (ComplexShape.up ℤ)).app L).hom).f j =
        (HomologicalComplex.singleLeftXIso (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
            (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) L j).hom ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding X.O).hom.app
            (_root_.SheafOfModules.unit
              (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).app (L.X j) := rfl
    rw [tensorComplexFlipIso_comp_totalSingleIso_hom_f, hright, Category.assoc,
      HomologicalComplex.ι_mapBifunctorNatIso_hom_assoc,
      HomologicalComplex.ι_mapBifunctorFlipIso_hom_assoc,
      show (ComplexShape.up ℤ).σ (ComplexShape.up ℤ) (ComplexShape.up ℤ) j 0 = 1 by simp,
      one_smul, CochainComplex.KFlatBifunctor.ι_totalSingleIso_hom_f]
    exact (ιMapBifunctor_singleLeftXIso_hom_braiding X L j hij).symm
  · exact (HomologicalComplex.isZero_obj_obj_single_obj_X_left
      (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) L i j hi).eq_of_src
        _ _

/-- **The left unit law of total tensor complexes:** the Koszul flip followed by
the unit law of total complexes is the single-column collapse followed by the degreewise
sheaf-level left unit law.  The degreewise right unit law is common to both sides — the left
unit law `DCAG.SheafOfModules.unitSheafTensorNatIso` is *defined* as the braiding followed by
it — so this is `tensorComplexFlipIso_totalSingleIso` whiskered with
`DCAG.SheafOfModules.rowComplexUnitIso`. -/
lemma tensorComplexFlipIso_tensorComplexUnitIso (L : CochainComplex (Modules X.O) ℤ) :
    (DCAG.SheafOfModules.Tensor.tensorComplexFlipIso X.O (unitComplex X) L).hom ≫
        (DCAG.SheafOfModules.tensorComplexUnitIso X.O L).hom =
      (HomologicalComplex.mapBifunctorSingleLeftNatIso
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
          (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).hom.app L ≫
        ((NatIso.mapHomologicalComplex (DCAG.SheafOfModules.unitSheafTensorNatIso (Y := X))
            (ComplexShape.up ℤ)).app L).hom ≫
          ((Functor.mapHomologicalComplexIdIso (Modules X.O) (ComplexShape.up ℤ)).app L).hom := by
  refine (Category.assoc _ _ _).symm.trans
    ((tensorComplexFlipIso_totalSingleIso X L =≫
      (DCAG.SheafOfModules.rowComplexUnitIso X.O L).hom).trans ?_)
  exact Category.assoc _ _ _

namespace DerivedTensorProduct

variable (T : DerivedTensorProduct X.O)

/-- **The left unit constraint of a derived tensor product as a natural transformation**
`𝒪[0] ⊗^L_𝒪 - ⟶ id`: the commutativity constraint at the unit followed by the unit constraint
on the right, both of which are natural. -/
def leftUnitTrans : T.tensor.obj (unitObject X) ⟶ 𝟭 (DerivedModules X.O) :=
  (braidingTrans X T).app (unitObject X) ≫ rightUnitTrans X T

/-- **The left unit constraint is the transformation `leftUnitTrans` at that object.**  Both
factors are their own transformations there, by `braidingIso_hom_eq` and
`rightUnitIso_hom_eq`, and `leftUnitIso` is their composite by definition. -/
lemma leftUnitTrans_app (A : DerivedModules X.O) :
    (leftUnitTrans X T).app A = (T.leftUnitIso X A).hom := by
  exact congrArg₂ (· ≫ ·) (braidingIso_hom_eq ..).symm (rightUnitIso_hom_eq ..).symm

/-- **At the class of a K-flat complex the left unit constraint is model-free**: it is the
K-flat comparison of `(𝒪[0], L)` followed by the Koszul flip of total complexes and the unit
law of total complexes.  The comparison of the exchanged pair that the commutativity constraint
ends with is cancelled by the one the unit constraint on the right begins with, those two being
equal by `comparisonRight_eq_comparison`. -/
lemma leftUnitTrans_app_Q (L : CochainComplex (Modules X.O) ℤ)
    (hL : DCAG.SheafOfModules.IsKFlat X.O L) :
    (leftUnitTrans X T).app (DerivedCategory.Q.obj L) =
      (T.comparison (unitComplex X) L
          (DCAG.SheafOfModules.isKFlat_single_unit X.O) hL).hom ≫
        DerivedCategory.Q.map
          ((DCAG.SheafOfModules.Tensor.tensorComplexFlipIso X.O (unitComplex X) L).hom ≫
            (DCAG.SheafOfModules.tensorComplexUnitIso X.O L).hom) := by
  have hb : ((braidingTrans X T).app (unitObject X)).app (DerivedCategory.Q.obj L) =
      (T.comparison (unitComplex X) L
          (DCAG.SheafOfModules.isKFlat_single_unit X.O) hL).hom ≫
        DerivedCategory.Q.map
            (DCAG.SheafOfModules.Tensor.tensorComplexFlipIso X.O (unitComplex X) L).hom ≫
          (T.comparison L (unitComplex X) hL
            (DCAG.SheafOfModules.isKFlat_single_unit X.O)).inv :=
    braidingTrans_app_app X T (unitComplex X) L
      (DCAG.SheafOfModules.isKFlat_single_unit X.O) hL
  rw [leftUnitTrans, NatTrans.comp_app, hb, rightUnitTrans_app_Q,
    T.comparisonRight_eq_comparison L (unitComplex X) hL
      (DCAG.SheafOfModules.isKFlat_single_unit X.O),
    DerivedCategory.Q.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end DerivedTensorProduct

end DCAG.DerivedTensor.RingedSite

end
