/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/ScalarBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.TensorComplex.MapSummand
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Tags.StacksAttribute

/-!
# K-flatness and scalar base change

Let `R → R'` be a homomorphism of commutative rings, `K` a complex of `R`-modules and `L` a complex
of `R'`-modules.  Then `L ⊗_{R'} (R' ⊗_R K) ≅ L ⊗_R K` as complexes of `R`-modules, and `R' ⊗_R K`
is K-flat if `K` is.

## Main definitions

* `CochainComplex.KFlat.ScalarBaseChange.projectionFormulaIso`: the projection formula for one
  pair of modules.
* `CochainComplex.KFlat.ScalarBaseChange.baseChangeTensorIsoX`: its degreewise form on the
  antidiagonal summands of a total complex.
* `CochainComplex.KFlat.ScalarBaseChange.baseChangeTensorIso`: the resulting isomorphism of
  total complexes.

## Main results

* `CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars`: extension of scalars preserves
  K-flatness.
* `CochainComplex.KFlat.ScalarBaseChange.baseChangeTensorIso_naturality`: the comparison of
  total complexes is natural in the complex over `R`.
* `CochainComplex.KFlat.ScalarBaseChange.projectionFormulaIso_natural_left` and
  `CochainComplex.KFlat.ScalarBaseChange.projectionFormulaIso_natural_right`: the projection formula
  is natural in both module variables.

## References

* [The Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
* [The Stacks Project, Tag 064K](https://stacks.math.columbia.edu/tag/064K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe uR uA v

namespace CochainComplex.KFlat.ScalarBaseChange

/-- Left tensoring by a fixed complex acts on the antidiagonal summand `N^i ⊗ K^j` by the
identity on `N^i` and the given map on `K^j`. -/
private lemma ι_tleftCochain_map
    {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
    [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
    [∀ K L : CochainComplex C ℤ,
      HomologicalComplex.HasMapBifunctor K L (curriedTensor C) (.up ℤ)]
    (N : CochainComplex C ℤ) {K L : CochainComplex C ℤ} (g : K ⟶ L)
    (i j n : ℤ) (h : i + j = n) :
    HomologicalComplex.ιTensorObj N K i j n h ≫ ((CochainComplex.tleftCochain N).map g).f n =
      (N.X i ◁ g.f j) ≫ HomologicalComplex.ιTensorObj N L i j n h := by
  change HomologicalComplex.ιMapBifunctor N K (curriedTensor C) (.up ℤ) i j n h ≫
    (HomologicalComplex.mapBifunctorMap (𝟙 N) g (curriedTensor C) (.up ℤ)).f n = _
  rw [HomologicalComplex.ι_mapBifunctorMap]
  simp

section ProjectionFormula

open CategoryTheory.MonoidalCategory HomologicalComplex
open scoped TensorProduct

variable {R : Type uR} {R' : Type uA} [CommRing R] [CommRing R']

/-- The projection formula `V ⊗_{R'} (R' ⊗_R W) ≅ V ⊗_R W` for a ring homomorphism
`φ : R →+* R'`, an `R'`-module `V` and an `R`-module `W`, read as an isomorphism of
`R`-modules. -/
noncomputable def projectionFormulaIso (φ : R →+* R') (V : ModuleCat.{max v uR uA} R') (W :
    ModuleCat.{max v uR uA} R) :
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  (ModuleCat.restrictScalars.{max v uR uA} φ).obj
      (V ⊗ (ModuleCat.extendScalars.{uR, uA, max v uR uA} φ).obj W)
      ≅ (ModuleCat.restrictScalars.{max v uR uA} φ).obj V ⊗ W :=
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  letI : Algebra R R' := φ.toAlgebra
  letI : Module R V := ((ModuleCat.restrictScalars.{max v uR uA} φ).obj V).isModule
  letI : IsScalarTower R R' V := ⟨fun a b v ↦ by
    change (φ a * b) • v = φ a • b • v
    rw [mul_smul]⟩
  let e2 : (V ⊗[R'] (R' ⊗[R] W)) ≃ₗ[R] (V ⊗[R] W) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R R' R' V W).restrictScalars R
  LinearEquiv.toModuleIso e2

/-- The degree-`n` component of the base-change comparison: on each antidiagonal summand it is
the projection formula, and restriction of scalars preserves the coproduct of those summands. -/
noncomputable def baseChangeTensorIsoX (φ : R →+* R')
    (K : CochainComplex (ModuleCat.{max v uR uA} R) ℤ) (L : CochainComplex (ModuleCat.{max v uR uA}
      R') ℤ) (n : ℤ) :
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  ((restrictScalarsLarge.{v, uR, uA} φ).obj
      (HomologicalComplex.tensorObj L ((extendScalarsLarge.{v, uR, uA} φ).obj K))).X n
      ≅ (HomologicalComplex.tensorObj ((restrictScalarsLarge.{v, uR, uA} φ).obj L) K).X n :=
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  { hom := GradedObject.Monoidal.mapTensorObjDesc (ModuleCat.restrictScalars.{max v uR uA} φ)
      fun q pp h ↦ (projectionFormulaIso φ (L.X q) (K.X pp)).hom ≫
        GradedObject.Monoidal.ιTensorObj ((restrictScalarsLarge.{v, uR, uA} φ).obj L).X K.X q pp n h
    inv := GradedObject.Monoidal.tensorObjDesc
      (X₁ := ((restrictScalarsLarge.{v, uR, uA} φ).obj L).X) fun q pp h ↦
      (projectionFormulaIso φ (L.X q) (K.X pp)).inv ≫
        (ModuleCat.restrictScalars.{max v uR uA} φ).map
        (GradedObject.Monoidal.ιTensorObj L.X
          ((extendScalarsLarge.{v, uR, uA} φ).obj K).X q pp n h)
    hom_inv_id := GradedObject.Monoidal.map_tensorObj_ext
      (ModuleCat.restrictScalars.{max v uR uA} φ) fun q pp h ↦ by
      exact (projectionFormulaIso φ (L.X q) (K.X pp)).comp_comp_eq_comp_id
        (GradedObject.Monoidal.map_ιTensorObj_mapTensorObjDesc _ _ q pp h)
        (GradedObject.Monoidal.ι_tensorObjDesc _ q pp h)
    inv_hom_id := GradedObject.Monoidal.tensorObj_ext _ _ fun q pp h ↦ by
      exact (projectionFormulaIso φ (L.X q) (K.X pp)).symm.comp_comp_eq_comp_id
        (GradedObject.Monoidal.ι_tensorObjDesc _ q pp h)
        (GradedObject.Monoidal.map_ιTensorObj_mapTensorObjDesc _ _ q pp h) }

/-- The inverse degreewise base-change comparison, read on an antidiagonal summand. -/
theorem baseChangeTensorIsoX_inv_ι (φ : R →+* R')
    (K : CochainComplex (ModuleCat.{max v uR uA} R) ℤ) (L : CochainComplex (ModuleCat.{max v uR uA}
      R') ℤ) (n : ℤ)
    (q pp : ℤ) (h : q + pp = n) :
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  GradedObject.Monoidal.ιTensorObj ((restrictScalarsLarge.{v, uR, uA} φ).obj L).X K.X q pp n h
      ≫ (baseChangeTensorIsoX φ K L n).inv
      = (projectionFormulaIso φ (L.X q) (K.X pp)).inv ≫
        (ModuleCat.restrictScalars.{max v uR uA} φ).map
          (GradedObject.Monoidal.ιTensorObj L.X
            ((extendScalarsLarge.{v, uR, uA} φ).obj K).X q pp n h) :=
  let : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  let : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  let : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  let : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  let : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  let : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  by
  exact GradedObject.Monoidal.ι_tensorObjDesc (fun q pp h ↦
      (projectionFormulaIso φ (L.X q) (K.X pp)).inv ≫
        (ModuleCat.restrictScalars.{max v uR uA} φ).map
          (GradedObject.Monoidal.ιTensorObj L.X
            ((extendScalarsLarge.{v, uR, uA} φ).obj K).X q pp n h)) q pp h

/-- The degreewise base-change comparison, read on an antidiagonal summand. -/
theorem baseChangeTensorIsoX_hom_ι (φ : R →+* R')
    (K : CochainComplex (ModuleCat.{max v uR uA} R) ℤ) (L : CochainComplex (ModuleCat.{max v uR uA}
      R') ℤ) (n : ℤ)
    (q pp : ℤ) (h : q + pp = n) :
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  (ModuleCat.restrictScalars.{max v uR uA} φ).map
        (GradedObject.Monoidal.ιTensorObj L.X ((extendScalarsLarge.{v, uR, uA} φ).obj K).X q pp n h)
      ≫ (baseChangeTensorIsoX φ K L n).hom
      = (projectionFormulaIso φ (L.X q) (K.X pp)).hom ≫
        GradedObject.Monoidal.ιTensorObj
          ((restrictScalarsLarge.{v, uR, uA} φ).obj L).X K.X q pp n h := by
  exact (Iso.eq_comp_inv _).1 ((Category.assoc _ _ _).trans
    ((_ ≫= baseChangeTensorIsoX_inv_ι φ K L n q pp h).trans (Iso.hom_inv_id_assoc _ _))).symm

/-- The projection formula is natural in the `R'`-module variable. -/
theorem projectionFormulaIso_natural_left (φ : R →+* R') {V V' : ModuleCat.{max v uR uA}
    R'} (W : ModuleCat.{max v uR uA} R)
    (f : V ⟶ V') :
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  (ModuleCat.restrictScalars.{max v uR uA} φ).map (f ▷ (ModuleCat.extendScalars.{uR, uA, max v uR
    uA} φ).obj W)
        ≫ (projectionFormulaIso φ V' W).hom
      = (projectionFormulaIso φ V W).hom ≫ ((ModuleCat.restrictScalars.{max v uR uA} φ).map f ▷ W)
        := by
  let : Module R' ((ModuleCat.restrictScalars φ).obj (ModuleCat.of R' R') ⊗[R] W) :=
    ((ModuleCat.extendScalars φ).obj W).isModule
  refine ModuleCat.hom_ext (LinearMap.ext (TensorProduct.apply_eq_of_tmul_tmul
    fun (v : _) (r' : R') w ↦ ?_))
  exact congrArg (fun z : (ModuleCat.restrictScalars φ).obj V' ↦ z ⊗ₜ[R] w)
    (_root_.map_smul f.hom r' v).symm

/-- The projection formula is natural in the `R`-module variable. -/
theorem projectionFormulaIso_natural_right (φ : R →+* R') (V : ModuleCat.{max v uR uA} R')
    {W W' : ModuleCat.{max v uR uA} R}
    (g : W ⟶ W') :
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  (ModuleCat.restrictScalars.{max v uR uA} φ).map (V ◁ (ModuleCat.extendScalars.{uR, uA, max v uR
    uA} φ).map g)
        ≫ (projectionFormulaIso φ V W').hom
      = (projectionFormulaIso φ V W).hom ≫ ((ModuleCat.restrictScalars.{max v uR uA} φ).obj V ◁ g)
        :=
  let : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  let : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  let : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  let : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  let : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  let : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  by
  let : Module R' ((ModuleCat.restrictScalars φ).obj (ModuleCat.of R' R') ⊗[R] W) :=
    ((ModuleCat.extendScalars φ).obj W).isModule
  refine ModuleCat.hom_ext (LinearMap.ext (TensorProduct.apply_eq_of_tmul_tmul
    fun (v : _) (r' : R') w ↦ ?_))
  rfl

/-- The total differential of a tensor product of complexes, read on an antidiagonal summand as
the sum of the two Koszul-signed partial differentials. -/
@[sga "4 XVII 1.1.10" "(i)"]
theorem ι_tensorObj_d (A B : CochainComplex (ModuleCat.{max v uR} R) ℤ) (q pp i j : ℤ) (h :
    q + pp = i) :
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, v};
  letI : MonoidalCategory (ModuleCat.{max v uR} R) := ModuleCat.liftedModuleMonoidal.{uR, v};
  letI : MonoidalPreadditive (ModuleCat.{max v uR} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, v};
  GradedObject.Monoidal.ιTensorObj A.X B.X q pp i h ≫ (HomologicalComplex.tensorObj A B).d i j
    = HomologicalComplex.mapBifunctor.d₁ A B (curriedTensor (ModuleCat.{max v uR} R))
      (ComplexShape.up ℤ) q pp
        j
      + HomologicalComplex.mapBifunctor.d₂ A B (curriedTensor (ModuleCat.{max v uR} R))
        (ComplexShape.up
          ℤ) q pp j :=
  let : MonoidalCategoryStruct (ModuleCat.{max v uR} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, v};
  let : MonoidalCategory (ModuleCat.{max v uR} R) := ModuleCat.liftedModuleMonoidal.{uR, v};
  let : MonoidalPreadditive (ModuleCat.{max v uR} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, v};
  by
  change HomologicalComplex.ιMapBifunctor A B (curriedTensor (ModuleCat.{max v uR} R))
    (ComplexShape.up ℤ) q
      pp i h ≫ _ = _
  rw [show (HomologicalComplex.tensorObj A B).d i j = HomologicalComplex.mapBifunctor.D₁ A B
    (curriedTensor (ModuleCat.{max v uR} R))
      (ComplexShape.up ℤ) i j + HomologicalComplex.mapBifunctor.D₂ A B (curriedTensor
        (ModuleCat.{max v uR} R))
      (ComplexShape.up ℤ) i j from HomologicalComplex.mapBifunctor.d_eq _ _ _ _ _ _]
  rw [Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
      HomologicalComplex.mapBifunctor.ι_D₂]

/-- The degreewise base-change comparison on a summand of the total complex. -/
private theorem map_ιMapBifunctor_comp_baseChangeTensorIsoX_hom (φ : R →+* R')
    (K : CochainComplex (ModuleCat.{max v uR uA} R) ℤ)
    (L : CochainComplex (ModuleCat.{max v uR uA} R') ℤ) (a b n : ℤ) (h : a + b = n) :
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  (ModuleCat.restrictScalars.{max v uR uA} φ).map
      (HomologicalComplex.ιMapBifunctor L ((extendScalarsLarge.{v, uR, uA} φ).obj K)
        (curriedTensor (ModuleCat.{max v uR uA} R')) (ComplexShape.up ℤ) a b n h) ≫
      (baseChangeTensorIsoX φ K L n).hom =
    (projectionFormulaIso φ (L.X a) (K.X b)).hom ≫
      HomologicalComplex.ιMapBifunctor ((restrictScalarsLarge.{v, uR, uA} φ).obj L) K
        (curriedTensor (ModuleCat.{max v uR uA} R)) (ComplexShape.up ℤ) a b n h :=
  baseChangeTensorIsoX_hom_ι φ K L n a b h

/-- The differentials of the restriction of a complex. -/
private theorem restrictScalarsLarge_obj_d (φ : R →+* R')
    (M : CochainComplex (ModuleCat.{max v uR uA} R') ℤ) (i j : ℤ) :
    ((restrictScalarsLarge.{v, uR, uA} φ).obj M).d i j =
      (ModuleCat.restrictScalars.{max v uR uA} φ).map (M.d i j) := rfl

/-- The degreewise base-change comparisons commute with the total differentials. -/
theorem baseChangeTensorIso_comm (φ : R →+* R')
    (K : CochainComplex (ModuleCat.{max v uR uA} R) ℤ) (L : CochainComplex (ModuleCat.{max v uR uA}
      R') ℤ)
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  (baseChangeTensorIsoX φ K L i).hom ≫
      (HomologicalComplex.tensorObj ((restrictScalarsLarge.{v, uR, uA} φ).obj L) K).d i j
      = ((restrictScalarsLarge.{v, uR, uA} φ).obj
        (HomologicalComplex.tensorObj L ((extendScalarsLarge.{v, uR, uA} φ).obj K))).d i j
        ≫ (baseChangeTensorIsoX φ K L j).hom := by
  refine GradedObject.Monoidal.map_tensorObj_ext (ModuleCat.restrictScalars.{max v uR uA} φ)
    fun q pp h ↦ ?_
  have hij' : i + 1 = j := hij
  have hq : (q + 1) + pp = j := by lia
  have hp : q + (pp + 1) = j := by lia
  exact Functor.map_comp_comp_eq (ModuleCat.restrictScalars.{max v uR uA} φ)
    ((ι_tensorObj_d.{uA, max v uR} L _ q pp i j h).trans (congrArg₂ (· + ·)
      (HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ rfl pp j hq)
      (HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ q rfl j hp)))
    ((ι_tensorObj_d.{uR, max v uA} ((restrictScalarsLarge.{v, uR, uA} φ).obj L) K q pp i j h).trans
      (congrArg₂ (· + ·) (HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ rfl pp j hq)
        (HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ q rfl j hp)))
    (baseChangeTensorIsoX_hom_ι φ K L i q pp h) (baseChangeTensorIsoX_hom_ι φ K L j _ _ _)
    (baseChangeTensorIsoX_hom_ι φ K L j _ _ _) (projectionFormulaIso_natural_left φ (K.X pp) _)
    (projectionFormulaIso_natural_right φ (L.X q) _)

/-- The base-change comparison of total complexes: the underlying complex of `R`-modules of
`L ⊗_{R'} (R' ⊗_R K)` is `L ⊗_R K`. -/
noncomputable def baseChangeTensorIso (φ : R →+* R')
    (K : CochainComplex (ModuleCat.{max v uR uA} R) ℤ) (L : CochainComplex (ModuleCat.{max v uR uA}
      R') ℤ) :
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  ((restrictScalarsLarge.{v, uR, uA} φ).obj
      (HomologicalComplex.tensorObj L ((extendScalarsLarge.{v, uR, uA} φ).obj K)))
      ≅ (HomologicalComplex.tensorObj ((restrictScalarsLarge.{v, uR, uA} φ).obj L) K) :=
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  (HomologicalComplex.Hom.isoOfComponents (baseChangeTensorIsoX φ K L)
    (baseChangeTensorIso_comm φ K L) :)

/-- Maps `e`, `e'` that are given on `ι`, `ι'` by `π`, `π'` commute with `t`, `t'` when `π`, `π'` do
so with the maps `a`, `a'` that give `t`, `t'`. -/
private theorem map_comp_map_comp_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {S S' X X' : C} {T T' Y Y' : D} {ι : S ⟶ X} {ι' : S' ⟶ X'} {t : X ⟶ X'} {a : S ⟶ S'}
    (ht : ι ≫ t = a ≫ ι') {κ : T ⟶ Y} {κ' : T' ⟶ Y'} {t' : Y ⟶ Y'} {a' : T ⟶ T'}
    (ht' : κ ≫ t' = a' ≫ κ') {e : F.obj X ⟶ Y} {e' : F.obj X' ⟶ Y'} {π : F.obj S ⟶ T}
    {π' : F.obj S' ⟶ T'} (he : F.map ι ≫ e = π ≫ κ) (he' : F.map ι' ≫ e' = π' ≫ κ')
    (ha : F.map a ≫ π' = π ≫ a') : F.map ι ≫ F.map t ≫ e' = F.map ι ≫ e ≫ t' := by
  rw [reassoc_of% he, ht', ← F.map_comp_assoc, ht, F.map_comp_assoc, he', reassoc_of% ha]

/-- The base-change comparison is natural in the complex over `R` in each degree. -/
private theorem baseChangeTensorIsoX_naturality (φ : R →+* R')
    {K K' : CochainComplex (ModuleCat.{max v uR uA} R) ℤ}
    (g : K ⟶ K') (L : CochainComplex (ModuleCat.{max v uR uA} R') ℤ) (n : ℤ) :
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  (ModuleCat.restrictScalars.{max v uR uA} φ).map (((CochainComplex.tleftCochain L).map
        ((extendScalarsLarge.{v, uR, uA} φ).map g)).f n) ≫ (baseChangeTensorIsoX φ K' L n).hom =
    (baseChangeTensorIsoX φ K L n).hom ≫
      ((CochainComplex.tleftCochain ((restrictScalarsLarge.{v, uR, uA} φ).obj L)).map g).f n := by
  let : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  let : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  let : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  let : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  let : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  let : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  exact GradedObject.Monoidal.map_tensorObj_ext (ModuleCat.restrictScalars.{max v uR uA} φ)
    fun i j h ↦ map_comp_map_comp_eq _ (CochainComplex.ι_tleftCochain_map L _ h)
      (CochainComplex.ι_tleftCochain_map ((restrictScalarsLarge.{v, uR, uA} φ).obj L) g h)
      (baseChangeTensorIsoX_hom_ι φ K L n i j h) (baseChangeTensorIsoX_hom_ι φ K' L n i j h)
      (projectionFormulaIso_natural_right φ (L.X i) (g.f j))

/-- The base-change comparison of total complexes is natural in the complex over `R`. -/
lemma baseChangeTensorIso_naturality (φ : R →+* R')
    {K K' : CochainComplex (ModuleCat.{max v uR uA} R) ℤ}
    (g : K ⟶ K') (L : CochainComplex (ModuleCat.{max v uR uA} R') ℤ) :
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  letI : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  letI : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  (restrictScalarsLarge.{v, uR, uA} φ).map
        ((CochainComplex.tleftCochain L).map ((extendScalarsLarge.{v, uR, uA} φ).map g)) ≫
      ((baseChangeTensorIso φ K' L).hom :) =
    ((baseChangeTensorIso φ K L).hom :) ≫
      ((CochainComplex.tleftCochain ((restrictScalarsLarge.{v, uR, uA} φ).obj L)).map g :) := 
  HomologicalComplex.hom_ext _ _ (baseChangeTensorIsoX_naturality φ g L)

/-- Stacks 06Y1. Extension of scalars along `φ : R →+* R'` carries a K-flat complex of
`R`-modules to a K-flat complex of `R'`-modules: tensoring over `R'` with the base change is,
after restriction of scalars, tensoring over `R`, and restriction of scalars reflects
acyclicity. -/
@[stacks 06Y1]
lemma kFlat_extendScalars (φ : R →+* R')
    (K : CochainComplex (ModuleCat.{max v uR uA} R) ℤ)
    (hK : CochainComplex.KFlat.{uR, max v uA} K) :
    CochainComplex.KFlat.{uA, max v uR} ((extendScalarsLarge.{v, uR, uA} φ).obj K) := by
  let : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA};
  let : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidal.{uR, max v uA};
  let : MonoidalPreadditive (ModuleCat.{max v uR uA} R) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uR, max v uA};
  let : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR};
  let : MonoidalCategory (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidal.{uA, max v uR};
  let : MonoidalPreadditive (ModuleCat.{max v uR uA} R') :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uA, max v uR};
  intro L hL
  exact (CochainComplex.restrictScalarsLarge_acyclic_iff φ _).1 <| HomologicalComplex.Acyclic.of_iso
    (baseChangeTensorIso φ K L).symm
      (hK _ ((CochainComplex.restrictScalarsLarge_acyclic_iff φ L).2 hL))

end ProjectionFormula

end CochainComplex.KFlat.ScalarBaseChange
