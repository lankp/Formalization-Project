/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedTensorReseat.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/Monoidal/DerivedTensorReseatConstraints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files joined; names of modules,
docstrings and one statement.
-/
module

public import Preliminaries.Categories.Monoidal.ReseatConstraints
public import Preliminaries.CohomologyOfSheaves.InternalHom.MonoidalStructure
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.DerivedTensorIsoComparison

/-!
# The monoidal structure of `D(O)` with the canonical derived tensor product

Let `(C, O)` be a small ringed site. The derived category `D(O)` has a symmetric monoidal structure
whose tensor product is equal to the canonical derived tensor product
`DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct` and whose unit is equal to `O` in
degree zero. On K-flat complexes its associator, its braiding and its right unitor
are those of complexes.

## Main definitions

* `DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal`,
  `DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric`: this structure.

## Main results

* `DCAG.SheafOfModules.DerivedMonoidal.canonicalComparison_associator`,
  `DCAG.SheafOfModules.DerivedMonoidal.canonicalComparison_braiding`,
  `DCAG.SheafOfModules.DerivedMonoidal.canonicalComparison_rightUnitor`: the constraints on K-flat
  complexes.

## Implementation notes

The constraints and the comparison with complexes are also stated for the bifunctor itself
(`canonicalAssociatorHom` and the definitions after it).  Then a statement on `D(O)` needs no choice
between the two monoidal structures.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.KFlatBifunctor

universe d u

namespace DCAG.SheafOfModules.DerivedMonoidal

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasDerivedCategory.{d} (Mod R)]

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  CochainComplex.symmetricCategory

/-! ### The monoidal structure -/

/-- The monoidal structure on `D(O)` whose tensor product is equal to the canonical derived tensor
product and whose unit is equal to `O` in degree zero. -/
@[instance_reducible]
def canonicalDerivedMonoidal : MonoidalCategory (DerivedModules R) :=
  @reseat (DerivedModules R) _ (derivedMonoidal R) _ _
    (monoidalTensorCanonicalIso R) (canonicalUnitIso R)

/-- The tensor product of `canonicalDerivedMonoidal` is the canonical derived tensor product. -/
theorem curriedTensor_canonicalDerivedMonoidal :
    @curriedTensor (DerivedModules R) _ (canonicalDerivedMonoidal R) =
      DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor R :=
  @curriedTensor_reseat (DerivedModules R) _ (derivedMonoidal R) _ _
    (monoidalTensorCanonicalIso R) (canonicalUnitIso R)

/-- The unit of `canonicalDerivedMonoidal` is `O` in degree zero. -/
theorem tensorUnit_canonicalDerivedMonoidal :
    @tensorUnit (DerivedModules R) _ (canonicalDerivedMonoidal R).toMonoidalCategoryStruct =
      (DerivedCategory.singleFunctor (Mod R) 0).obj
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)) :=
  @tensorUnit_reseat (DerivedModules R) _ (derivedMonoidal R) _ _
    (monoidalTensorCanonicalIso R) (canonicalUnitIso R)

/-- The monoidal structure `canonicalDerivedMonoidal` is symmetric. -/
@[instance_reducible]
def canonicalDerivedSymmetric :
    @SymmetricCategory (DerivedModules R) _ (canonicalDerivedMonoidal R) :=
  @reseatSymmetric (DerivedModules R) _ (derivedMonoidal R) _ _ (derivedSymmetric R)
    (monoidalTensorCanonicalIso R) (canonicalUnitIso R)

/-- For K-flat complexes the tensor product of `canonicalDerivedMonoidal` is the total complex of
`- ⊗_O -`. -/
def canonicalComparison (K L : Complexes R) (hK : DCAG.SheafOfModules.KFlat R K)
    (hL : DCAG.SheafOfModules.KFlat R L) :
    letI := canonicalDerivedMonoidal R
    DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj (K ⊗ L) :=
  (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R).comparison K L hK hL

attribute [local instance] kFlatQ_isLocalization kFlatQLeft_isLocalization
attribute [local instance 10000] CochainComplex.symmetricCategory

/-- The tensor product of complexes of `O`-modules. -/
local instance (priority := 100000) monoidalCategoryStructComplexes :
    MonoidalCategoryStruct (Complexes R) := inferInstance

/-! ### The comparison with the tensor product of complexes -/

omit [HasDerivedCategory.{d} (Mod R)] in
/-- The tensor product of two K-flat complexes of `O`-modules is K-flat. -/
theorem kFlat_tensor_complexes {K L : Complexes R}
    (hK : DCAG.SheafOfModules.KFlat R K) (hL : DCAG.SheafOfModules.KFlat R L) :
    DCAG.SheafOfModules.KFlat R ((K ⊗ L : Complexes R)) :=
  CochainComplex.KFlatMonoidal.kFlat_tensor (Mod R) hK hL

omit [HasDerivedCategory.{d} (Mod R)] in
/-- The unit of the complexes of `O`-modules is K-flat. -/
theorem kFlat_tensorUnit_complexes :
    DCAG.SheafOfModules.KFlat R ((𝟙_ (Complexes R) : Complexes R)) :=
  CochainComplex.KFlatMonoidal.kFlat_tensorUnit (Mod R)

/-- The isomorphism `derivedTensorBifunctorIso` on objects. -/
theorem derivedTensorBifunctorIso_hom_app_app_eq (X Y : DerivedModules R) :
    ((derivedTensorBifunctorIso R).hom.app X).app Y =
      CochainComplex.KFlatMonoidal.derivedTensorCompare (Mod R) (exists_kFlat_resolution R)
        X Y :=
  congrArg (fun τ ↦ (τ.app X).app Y)
    (CochainComplex.KFlatMonoidal.derivedMonoidalTensorIso_hom (Mod R)
      (exists_kFlat_resolution R))

/-- The isomorphism of the tensor product of `D(O)` with a derived tensor product `T` is a composite
through the derived functor of `- ⊗_O -`. -/
theorem reseatIso_trans_hom (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct R)
    (X Y : DerivedModules R) :
    letI := derivedMonoidal R
    (reseatIso (derivedTensorBifunctorIso R ≪≫ derivedBifunctorTensorIso R T) X Y).hom =
      ((derivedTensorBifunctorIso R).hom.app X).app Y ≫
        ((derivedBifunctorTensorIso R T).hom.app X).app Y :=
  rfl

/-- The isomorphism of the derived functor of `- ⊗_O -` with a derived tensor product `T` commutes
with the isomorphisms `K ⊗ L ≅ Tot(K ⊗_O L)` for K-flat complexes. -/
theorem derivedBifunctorTensorIso_comp_comparison
    (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct R) (K L : Complexes R)
    (hK : DCAG.SheafOfModules.KFlat R K) (hL : DCAG.SheafOfModules.KFlat R L) :
    ((derivedBifunctorTensorIso R T).hom.app (DerivedCategory.Q.obj K)).app
          (DerivedCategory.Q.obj L) ≫ (T.comparison K L hK hL).hom =
      (comparison (curriedTensor (Mod R)) K L
        (CochainComplex.KFlatMonoidal.kFlatLeft_of_kFlat (Mod R) hK) hL).hom :=
  (congrArg (fun v ↦ v ≫ (T.comparison K L hK hL).hom)
        (derivedBifunctorTensorIso_hom_app_app R T K L hK hL)).trans
    (((Category.assoc _ _ _).trans
          (congrArg (fun v ↦ (comparisonRight (curriedTensor (Mod R)) K L hL).hom ≫ v)
            (Iso.inv_hom_id (T.comparison K L hK hL)))).trans
      ((Category.comp_id _).trans
        (comparisonRight_hom_eq_comparison_hom (curriedTensor (Mod R)) K L
          (CochainComplex.KFlatMonoidal.kFlatLeft_of_kFlat (Mod R) hK) hL)))

/-- The canonical derived tensor product as a bifunctor on `D(O)`. -/
def derivedTensorBifunctorOfSite :
    DerivedModules R ⥤ DerivedModules R ⥤ DerivedModules R :=
  DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor R

/-- The isomorphism `canonicalComparison` as a morphism from the value of the bifunctor. -/
def canonicalComparisonHom (K L : Complexes R)
    (hK : DCAG.SheafOfModules.KFlat R K) (hL : DCAG.SheafOfModules.KFlat R L) :
    ((derivedTensorBifunctorOfSite R).obj (DerivedCategory.Q.obj K)).obj
        (DerivedCategory.Q.obj L) ⟶
      DerivedCategory.Q.obj ((K ⊗ L : Complexes R)) :=
  (canonicalComparison R K L hK hL).hom

/-- The isomorphism of the tensor product of `D(O)` with a derived tensor product `T` commutes with
the isomorphisms `K ⊗ L ≅ Tot(K ⊗_O L)` for K-flat complexes. -/
theorem reseatIso_comp_comparison (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct R)
    (K L : Complexes R) (hK : DCAG.SheafOfModules.KFlat R K)
    (hL : DCAG.SheafOfModules.KFlat R L) :
    letI := derivedMonoidal R
    (reseatIso (derivedTensorBifunctorIso R ≪≫ derivedBifunctorTensorIso R T)
          (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)).hom ≫
        (T.comparison K L hK hL).hom =
      (CochainComplex.KFlatMonoidal.derivedTensorIso (Mod R) (exists_kFlat_resolution R)
        hK hL).hom :=
  let := derivedMonoidal R
  (congrArg (fun v ↦ v ≫ (T.comparison K L hK hL).hom)
        (reseatIso_trans_hom R T (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L))).trans
    ((Category.assoc _ _ _).trans
      ((congrArg
            (fun v ↦ ((derivedTensorBifunctorIso R).hom.app (DerivedCategory.Q.obj K)).app
              (DerivedCategory.Q.obj L) ≫ v)
            (derivedBifunctorTensorIso_comp_comparison R T K L hK hL)).trans
        ((congrArg
              (fun v ↦ v ≫ (comparison (curriedTensor (Mod R)) K L
                (CochainComplex.KFlatMonoidal.kFlatLeft_of_kFlat (Mod R) hK) hL).hom)
              (derivedTensorBifunctorIso_hom_app_app_eq R (DerivedCategory.Q.obj K)
                (DerivedCategory.Q.obj L))).trans
          (CochainComplex.KFlatMonoidal.derivedTensorCompare_comp_comparison (Mod R)
            (exists_kFlat_resolution R) hK hL))))

/-- The statement `reseatIso_comp_comparison` for the canonical derived tensor product. -/
theorem reseatIso_comp_canonicalComparisonHom (K L : Complexes R)
    (hK : DCAG.SheafOfModules.KFlat R K) (hL : DCAG.SheafOfModules.KFlat R L) :
    letI := derivedMonoidal R
    (reseatIso (monoidalTensorCanonicalIso R) (DerivedCategory.Q.obj K)
          (DerivedCategory.Q.obj L)).hom ≫ canonicalComparisonHom R K L hK hL =
      (CochainComplex.KFlatMonoidal.derivedTensorIso (Mod R) (exists_kFlat_resolution R)
        hK hL).hom :=
  reseatIso_comp_comparison R
    (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct R) K L hK hL

/-! ### The constraints on K-flat complexes -/

/-- The associator of complexes in `D(O)`. -/
def complexAssociatorHom (K L M : Complexes R) :
    DerivedCategory.Q.obj (((K ⊗ L : Complexes R) ⊗ M : Complexes R)) ⟶
      DerivedCategory.Q.obj ((K ⊗ (L ⊗ M : Complexes R) : Complexes R)) :=
  DerivedCategory.Q.map (α_ K L M).hom

/-- The symmetry of complexes, with the Koszul signs, in `D(O)`. -/
def complexBraidingHom (K L : Complexes R) :
    DerivedCategory.Q.obj ((K ⊗ L : Complexes R)) ⟶
      DerivedCategory.Q.obj ((L ⊗ K : Complexes R)) :=
  DerivedCategory.Q.map (β_ K L).hom

/-- The right unitor of complexes in `D(O)`. -/
def complexRightUnitorHom (K : Complexes R) :
    DerivedCategory.Q.obj ((K ⊗ 𝟙_ (Complexes R) : Complexes R)) ⟶ DerivedCategory.Q.obj K :=
  DerivedCategory.Q.map (ρ_ K).hom

/-- The associator of `canonicalDerivedMonoidal`. -/
def canonicalAssociatorHom (X Y Z : DerivedModules R) :
    ((derivedTensorBifunctorOfSite R).obj
          (((derivedTensorBifunctorOfSite R).obj X).obj Y)).obj Z ⟶
      ((derivedTensorBifunctorOfSite R).obj X).obj
        (((derivedTensorBifunctorOfSite R).obj Y).obj Z) :=
  letI := canonicalDerivedMonoidal R
  (α_ X Y Z).hom

/-- The right unitor of `canonicalDerivedMonoidal`. -/
def canonicalRightUnitorHom (X : DerivedModules R) :
    ((derivedTensorBifunctorOfSite R).obj X).obj
        (DerivedCategory.Q.obj (𝟙_ (Complexes R))) ⟶ X :=
  letI := canonicalDerivedMonoidal R
  (ρ_ X).hom

/-- The left unitor of `canonicalDerivedMonoidal`. -/
def canonicalLeftUnitorHom (X : DerivedModules R) :
    ((derivedTensorBifunctorOfSite R).obj
          (DerivedCategory.Q.obj (𝟙_ (Complexes R)))).obj X ⟶ X :=
  letI := canonicalDerivedMonoidal R
  (λ_ X).hom

/-- The braiding of `canonicalDerivedMonoidal`. -/
def canonicalBraidingHom (X Y : DerivedModules R) :
    ((derivedTensorBifunctorOfSite R).obj X).obj Y ⟶
      ((derivedTensorBifunctorOfSite R).obj Y).obj X :=
  letI := canonicalDerivedMonoidal R
  letI := canonicalDerivedSymmetric R
  (β_ X Y).hom

/-- The morphism `f ⊗ Z` for the canonical derived tensor product. -/
def canonicalWhiskerRight {X Y : DerivedModules R} (f : X ⟶ Y) (Z : DerivedModules R) :
    ((derivedTensorBifunctorOfSite R).obj X).obj Z ⟶
      ((derivedTensorBifunctorOfSite R).obj Y).obj Z :=
  ((derivedTensorBifunctorOfSite R).map f).app Z

/-- The morphism `X ⊗ g` for the canonical derived tensor product. -/
def canonicalWhiskerLeft (X : DerivedModules R) {Y Z : DerivedModules R} (g : Y ⟶ Z) :
    ((derivedTensorBifunctorOfSite R).obj X).obj Y ⟶
      ((derivedTensorBifunctorOfSite R).obj X).obj Z :=
  ((derivedTensorBifunctorOfSite R).obj X).map g

/-- On K-flat complexes the associator of `canonicalDerivedMonoidal` is the associator of complexes
([Stacks, Tag 0FPT]). -/
theorem canonicalComparison_associator (K L M : Complexes R)
    (hK : DCAG.SheafOfModules.KFlat R K) (hL : DCAG.SheafOfModules.KFlat R L)
    (hM : DCAG.SheafOfModules.KFlat R M) :
    canonicalWhiskerRight R (canonicalComparisonHom R K L hK hL) (DerivedCategory.Q.obj M) ≫
        canonicalComparisonHom R (K ⊗ L) M (kFlat_tensor_complexes R hK hL) hM ≫
          complexAssociatorHom R K L M =
      canonicalAssociatorHom R (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
          (DerivedCategory.Q.obj M) ≫
        canonicalWhiskerLeft R (DerivedCategory.Q.obj K) (canonicalComparisonHom R L M hL hM) ≫
          canonicalComparisonHom R K (L ⊗ M) hK (kFlat_tensor_complexes R hL hM) :=
  let := derivedMonoidal R
  reseat_associator_comp_of_eq (monoidalTensorCanonicalIso R) (canonicalUnitIso R)
    (complexAssociatorHom R K L M)
    (reseatIso_comp_canonicalComparisonHom R K L hK hL)
    (reseatIso_comp_canonicalComparisonHom R L M hL hM)
    (reseatIso_comp_canonicalComparisonHom R (K ⊗ L) M (kFlat_tensor_complexes R hK hL) hM)
    (reseatIso_comp_canonicalComparisonHom R K (L ⊗ M) hK (kFlat_tensor_complexes R hL hM))
    (CochainComplex.KFlatMonoidal.associator_derivedTensorIso (Mod R)
      (exists_kFlat_resolution R) hK hL hM)

/-- On K-flat complexes the braiding of `canonicalDerivedMonoidal` is the symmetry of complexes
([Stacks, Tag 0FPT]). -/
theorem canonicalComparison_braiding (K L : Complexes R)
    (hK : DCAG.SheafOfModules.KFlat R K) (hL : DCAG.SheafOfModules.KFlat R L) :
    canonicalBraidingHom R (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) ≫
        canonicalComparisonHom R L K hL hK =
      canonicalComparisonHom R K L hK hL ≫ complexBraidingHom R K L :=
  let := derivedMonoidal R
  let := derivedSymmetric R
  reseatSymmetric_braiding_comp_of_eq (monoidalTensorCanonicalIso R) (canonicalUnitIso R)
    (complexBraidingHom R K L)
    (reseatIso_comp_canonicalComparisonHom R K L hK hL)
    (reseatIso_comp_canonicalComparisonHom R L K hL hK)
    (CochainComplex.KFlatMonoidal.braiding_derivedTensorIso (Mod R)
      (exists_kFlat_resolution R) hK hL).symm

/-- On a K-flat complex the right unitor of `canonicalDerivedMonoidal` is the right unitor of
complexes ([Stacks, Tag 0FPT]). -/
theorem canonicalComparison_rightUnitor (K : Complexes R)
    (hK : DCAG.SheafOfModules.KFlat R K) :
    canonicalRightUnitorHom R (DerivedCategory.Q.obj K) =
      canonicalComparisonHom R K (𝟙_ (Complexes R)) hK (kFlat_tensorUnit_complexes R) ≫
        complexRightUnitorHom R K :=
  let := derivedMonoidal R
  reseat_rightUnitor_comp_of_unitality (monoidalTensorCanonicalIso R) (canonicalUnitIso R)
    (complexRightUnitorHom R K)
    (reseatIso_comp_canonicalComparisonHom R K (𝟙_ (Complexes R)) hK
      (kFlat_tensorUnit_complexes R))
    (CochainComplex.KFlatMonoidal.rightUnitor_derivedTensorIso (Mod R)
      (exists_kFlat_resolution R) hK)

end DCAG.SheafOfModules.DerivedMonoidal

end
