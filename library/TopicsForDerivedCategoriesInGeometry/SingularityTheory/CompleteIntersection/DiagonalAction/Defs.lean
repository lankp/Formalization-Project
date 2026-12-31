/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Existence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.HomologicalFiltration
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Preliminaries.Categories.Shift.CommShiftTwoPostcomp
public import Preliminaries.CommutativeAlgebra.CategoryOfModules.RetractTensor
public import Preliminaries.CommutativeAlgebra.LinearAlgebra.SymmetricAlgebraCommute
public import Preliminaries.DerivedCategories.Shift.CommShiftTwo
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorToTensorCommShift
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.Tags.Attribute

/-!
# The action of the diagonal bimodule on the derived category: definitions

The definitions on which the statements of [Lan26l, Lemma 4.2 and Theorem 4.7] rest.  Let `k` be a
commutative ring and `R` a commutative `k`-algebra.  A class
$\xi \in \operatorname{Ext}^2_{R \otimes_k R}(R, R)$ of the diagonal bimodule `R` gives, for every
object `M` of `D(R)`, a morphism $\xi \otimes^{\mathbf L}_R M \colon M \to M[2]$: the tensor product
over the right action, read through the isomorphism $R \otimes^{\mathbf L}_R M \cong M$.

## Main definitions

In the namespace `DCAG.CompleteIntersection`:

* `diagonalModule`, `diagonal`: the diagonal bimodule, as a module over `R ⊗[k] R` and as an object
  of `D(R ⊗[k] R)`.
* `bimoduleTensor`: the functor `(P, M) ↦ P ⊗ᴸ_R M` from `D(R ⊗[k] R) × D(R)` to `D(R)`.
* `bimoduleTensorDiagonalIso`: the isomorphism `R ⊗ᴸ_R M ≅ M`, natural in `M`.
* `diagonalExtOperator`: the morphism $\xi \otimes^{\mathbf L}_R M \colon M \to M[2]$.

## Implementation notes

For a complex `M` of `R`-modules there is a canonical morphism `R ⊗ᴸ_R M ⟶ M` in `D(R)`, natural in
the complex (`tensorDiagonalComparison`): the composite of the comparison of derived with termwise
extension of scalars along the second inclusion `ι₂ : R → R ⊗[k] R` (AxiomMath, Stacks 06Y5); the
canonical morphism from the derived tensor product to the total tensor complex (AxiomMath, Stacks
06YU); the identification of the total tensor complex of `R[0]` and `L` with the termwise tensor
product (AxiomMath, Stacks 0662); and the isomorphism of `R`-modules
`R ⊗_{R ⊗[k] R} ((R ⊗[k] R) ⊗_R N) ≅ N`.  It descends to `D(R)`, and is an isomorphism there because
it is one when `M` is K-flat and every complex has a K-flat resolution (Stacks 06Y4).

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 4.1.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
  CochainComplex.KFlatBifunctor

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

-- the first inclusion `R → R ⊗[k] R`
set_option quotPrecheck false in
local notation "ι₁" =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R)).toRingHom

-- the second inclusion `R → R ⊗[k] R`
set_option quotPrecheck false in
local notation "ι₂" => (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom

/-! ### The tensor product over the right action -/

/-- The diagonal bimodule: `R` as a module over `R ⊗[k] R` through the multiplication
`R ⊗[k] R → R`. -/
def diagonalModule : ModuleCat.{u} (R ⊗[k] R) :=
  (ModuleCat.restrictScalars (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
    (ModuleCat.of R R)

/-- The diagonal bimodule `R` as an object of `D(R ⊗[k] R)`, in degree `0`.  An abbreviation, so
that extensions of the diagonal bimodule are its morphisms. -/
abbrev diagonal : DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) :=
  (DerivedCategory.singleFunctor _ 0).obj (diagonalModule k R)

/-- The functor `(P, M) ↦ P ⊗ᴸ_{R ⊗[k] R} Lι₂^* M` from `D(R ⊗[k] R) × D(R)` to `D(R ⊗[k] R)`:
the derived extension of scalars of `M` along the second inclusion `ι₂ : R → R ⊗[k] R`, tensored
with `P` over `R ⊗[k] R`. -/
def tensorExtend :
    DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) ⥤
      DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) :=
  CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor (R ⊗[k] R) ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom).functor

/-- The functor `(P, M) ↦ P ⊗ᴸ_{R ⊗[k] R} Lι₂^* M` commutes with the shifts in both variables,
with the sign `(-1) ^ (p * q)`. -/
instance instCommShift₂IntTensorExtend : (tensorExtend k R).CommShift₂Int :=
  inferInstanceAs
    ((CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor (R ⊗[k] R) ⋙
      (Functor.whiskeringLeft _ _ _).obj
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (Algebra.TensorProduct.includeRight (R := k) (A := R)
            (B := R)).toRingHom).functor).CommShift₂Int)

/-- The tensor product over the right action, `(P, M) ↦ P ⊗ᴸ_R M`, as a functor
`D(R ⊗[k] R) ⥤ D(R) ⥤ D(R)`: the derived extension of scalars of `M` along the second inclusion
`R → R ⊗[k] R`, tensored with `P` over `R ⊗[k] R`, restricted along the first inclusion. -/
def bimoduleTensor :
    DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) ⥤
      DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  tensorExtend k R ⋙ (Functor.whiskeringRight _ _ _).obj
    (ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R)
        (B := R)).toRingHom).mapDerivedCategory

/-- The tensor product over the right action commutes with the shifts in both variables, with
the sign `(-1) ^ (p * q)`: in particular each functor `M ↦ P ⊗ᴸ_R M` commutes with the shifts,
and so does each morphism `P ⊗ᴸ_R M ⟶ P' ⊗ᴸ_R M` induced by a morphism `P ⟶ P'`. -/
instance instCommShift₂IntBimoduleTensor : (bimoduleTensor k R).CommShift₂Int :=
  inferInstanceAs ((tensorExtend k R ⋙ (Functor.whiskeringRight _ _ _).obj
    (ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R)
        (B := R)).toRingHom).mapDerivedCategory).CommShift₂Int)

/-- The functor `M ↦ P ⊗ᴸ_R M` is derived extension of scalars along the second inclusion,
then the derived tensor product with `P`, then restriction along the first inclusion. -/
def bimoduleTensorObjIso (P : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) :
    (bimoduleTensor k R).obj P ≅
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom).functor ⋙
        (CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj P ⋙
        (ModuleCat.restrictScalars
          (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R)
            (B := R)).toRingHom).mapDerivedCategory :=
  Functor.associator _ _ _

/-! ### The diagonal bimodule is a unit -/

/-- The diagonal bimodule as a complex in degree `0`. -/
def diagonalComplex : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ :=
  (CochainComplex.singleFunctor _ 0).obj (diagonalModule k R)

/-- The derived tensor product with the diagonal bimodule is the derived functor of the tensor
product of complexes at the complex `R[0]`. -/
def tensorDiagonalIso :
    (canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj (diagonal k R) ≅
      (derivedBifunctor (curriedTensor (ModuleCat.{u} (R ⊗[k] R)))).obj
        (DerivedCategory.Q.obj (diagonalComplex k R)) :=
  (canonicalDerivedTensorProductFunctor (R ⊗[k] R)).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (diagonalModule k R)) ≪≫
    (derivedBifunctorCanonicalTensorIso (R ⊗[k] R)).symm.app _

/-- The total tensor complex of `R[0]` and a complex `L` of `R ⊗[k] R`-modules is the termwise
tensor product of `L` with the diagonal bimodule. -/
def diagonalComplexTensorIso (L : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ) :
    totalComplex (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) (diagonalComplex k R) L ≅
      ((tensorLeft (diagonalModule k R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj L :=
  TotalTensorComplex.SingleTensor.singleTensorIso (diagonalModule k R) L

/-- The total tensor complex with `R[0]` is the termwise tensor product with the diagonal
bimodule, as functors on complexes of `R ⊗[k] R`-modules. -/
def diagonalComplexTensorNatIso :
    (totalBifunctor (curriedTensor (ModuleCat.{u} (R ⊗[k] R)))).obj (diagonalComplex k R) ≅
      (tensorLeft (diagonalModule k R)).mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents (diagonalComplexTensorIso k R)
    fun {L L'} g ↦ by
      rw [← cancel_epi (diagonalComplexTensorIso k R L).inv, Iso.inv_hom_id_assoc, ← Category.assoc,
        ← cancel_mono (diagonalComplexTensorIso k R L').inv, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
      exact TotalTensorComplex.SingleTensor.singleTensorIso_naturality (diagonalModule k R) g

/-- The canonical morphism from the derived tensor product of the diagonal bimodule and a
complex `L` of `R ⊗[k] R`-modules to their termwise tensor product. -/
def tensorDiagonalToTermwise :
    DerivedCategory.Q ⋙ (canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj (diagonal k R) ⟶
      (tensorLeft (diagonalModule k R)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  Functor.whiskerLeft _ (tensorDiagonalIso k R).hom ≫
    toTensorSecond (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) (OneSided.exists_kFlat_quasiIso _)
      (diagonalComplex k R) ≫
    Functor.whiskerRight (diagonalComplexTensorNatIso k R).hom _

/-- For a complex `M` of `R`-modules, the restriction along the first inclusion of the termwise
tensor product of the diagonal bimodule with the termwise extension of scalars of `M` along the
second inclusion is `M`. -/
def restrictTensorDiagonalExtendComplexIso :
    (ModuleCat.extendScalars ι₂).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (tensorLeft (diagonalModule k R)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (ModuleCat.restrictScalars ι₁).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      𝟭 (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ModuleCat.retractTensorComplexIso
    (congrArg AlgHom.toRingHom Algebra.TensorProduct.lmul'_comp_includeRight)
    (congrArg AlgHom.toRingHom Algebra.TensorProduct.lmul'_comp_includeLeft) (ComplexShape.up ℤ)

/-- The functor `M ↦ R ⊗ᴸ_R M`, written as a composite of three functors.  An abbreviation, so that
the shift of the composite and its description on complexes apply. -/
abbrev tensorDiagonal :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (totalDerivedExtensionScalars.{u, u, u} ι₂).functor ⋙
    (canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj (diagonal k R) ⋙
    (ModuleCat.restrictScalars ι₁).mapDerivedCategory

/-- The canonical morphism from `R ⊗ᴸ_R M` to the derived tensor product of the diagonal bimodule
with the termwise extension of scalars of `M` along `ι₂`, over `R ⊗[k] R`. -/
def tensorDiagonalComparisonExtend :
    DerivedCategory.Q ⋙ tensorDiagonal k R ⟶
      (ModuleCat.extendScalars ι₂).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q ⋙
        (canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj (diagonal k R) ⋙
        (ModuleCat.restrictScalars ι₁).mapDerivedCategory :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (extendScalarsComparison ι₂) _ ≫
    (Functor.associator _ _ _).hom

/-- The canonical morphism from the derived tensor product with the diagonal bimodule to the
termwise one, with scalars restricted along `ι₁`. -/
def tensorDiagonalComparisonTensor :
    DerivedCategory.Q ⋙ (canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj (diagonal k R) ⋙
        (ModuleCat.restrictScalars ι₁).mapDerivedCategory ⟶
      ((tensorLeft (diagonalModule k R)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (ModuleCat.restrictScalars ι₁).mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
        DerivedCategory.Q :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (tensorDiagonalToTermwise k R) _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (ModuleCat.restrictScalars ι₁).mapDerivedCategoryFactors.hom ≫
    (Functor.associator _ _ _).inv

/-- The canonical morphism `R ⊗ᴸ_R M ⟶ M` in `D(R)` for a complex `M` of `R`-modules, natural in
the complex. -/
def tensorDiagonalComparison : DerivedCategory.Q ⋙ tensorDiagonal k R ⟶ DerivedCategory.Q :=
  tensorDiagonalComparisonExtend k R ≫
    Functor.whiskerLeft _ (tensorDiagonalComparisonTensor k R) ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (restrictTensorDiagonalExtendComplexIso k R).hom _ ≫
    (Functor.leftUnitor _).hom

/-- The morphism `R ⊗ᴸ_R M ⟶ M`, natural in `M` in `D(R)`. -/
def tensorDiagonalHom : tensorDiagonal k R ⟶ 𝟭 _ :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ tensorDiagonal k R) DerivedCategory.Q (tensorDiagonal k R) (𝟭 _)
    (tensorDiagonalComparison k R)

/-- The morphism `R ⊗ᴸ_R M ⟶ M` is an isomorphism: it is one for a K-flat complex `M`, and every
complex has a K-flat resolution. -/
instance instIsIsoTensorDiagonalHom : IsIso (tensorDiagonalHom k R) := by
  have h₀ (L : CochainComplex (ModuleCat.{u} (R ⊗[k] R)) ℤ) (hL : L.KFlat) :
      IsIso ((tensorDiagonalToTermwise k R).app L) := by
    have h : toTensor (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) (OneSided.exists_kFlat_quasiIso _)
        (diagonalComplex k R) L =
          (comparisonRight (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) (diagonalComplex k R) L
            hL).hom :=
      toTensor_eq_comparisonRight (curriedTensor (ModuleCat.{u} (R ⊗[k] R))) _ _ hL
    simp only [tensorDiagonalToTermwise, NatTrans.comp_app, Functor.whiskerLeft_app,
      toTensorSecond_app, Functor.whiskerRight_app, h]
    infer_instance
  have h₁ (M : CochainComplex (ModuleCat.{u} R) ℤ) (hM : M.KFlat) :
      IsIso ((tensorDiagonalComparison k R).app M) := by
    have : IsIso ((extendScalarsComparison ι₂).app M) :=
      (totalDerivedExtensionScalars.{u, u, u} ι₂).comparison_isIso_of_kFlat M hM
    have : IsIso ((tensorDiagonalToTermwise k R).app
        (((ModuleCat.extendScalars ι₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) :=
      h₀ _ (kFlat_baseChange ι₂ M hM)
    have : IsIso ((tensorDiagonalComparisonExtend k R).app M) := by
      dsimp only [tensorDiagonalComparisonExtend, NatTrans.comp_app, Functor.whiskerRight_app]
      infer_instance
    have : IsIso ((tensorDiagonalComparisonTensor k R).app
        (((ModuleCat.extendScalars ι₂).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)) := by
      dsimp only [tensorDiagonalComparisonTensor, NatTrans.comp_app, Functor.whiskerRight_app,
        Functor.whiskerLeft_app]
      infer_instance
    dsimp only [tensorDiagonalComparison, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app]
    infer_instance
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  obtain ⟨P, p, hP, -, hp, -⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u, u} (DerivedCategory.Q.objPreimage X)
  have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
  have : IsIso ((tensorDiagonalHom k R).app (DerivedCategory.Q.obj P)) := by
    have := h₁ P hP
    rw [tensorDiagonalHom, Localization.liftNatTrans_app]
    infer_instance
  exact (NatTrans.isIso_app_iff_of_iso (tensorDiagonalHom k R)
    (asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X)).mp this

/-- **The diagonal bimodule is a unit**: the isomorphism `R ⊗ᴸ_R M ≅ M`, natural in `M`, of
[Lan26l, Notation 4.1]. -/
def bimoduleTensorDiagonalIso :
    (bimoduleTensor k R).obj (diagonal k R) ≅ 𝟭 (DerivedCategory (ModuleCat.{u} R)) :=
  bimoduleTensorObjIso k R (diagonal k R) ≪≫ asIso (tensorDiagonalHom k R)

/-! ### The operators -/

variable {k R}

/-- The morphism `x ⊗ᴸ_R M : M ⟶ M⟦n⟧` in `D(R)` induced by a morphism `x : R ⟶ R⟦n⟧` of
`D(R ⊗[k] R)`, where `R` is the diagonal bimodule: the morphism
`R ⊗ᴸ_R M ⟶ R⟦n⟧ ⊗ᴸ_R M ≅ (R ⊗ᴸ_R M)⟦n⟧` read through `R ⊗ᴸ_R M ≅ M`. -/
def diagonalOperator {n : ℤ} (x : diagonal k R ⟶ (diagonal k R)⟦n⟧)
    (M : DerivedCategory (ModuleCat.{u} R)) : M ⟶ M⟦n⟧ :=
  (bimoduleTensor k R).unitShiftedHomAction .int (bimoduleTensorDiagonalIso k R) x M

/-- **Notation 4.1** (`not:local_action`).  For a class
$\xi \in \operatorname{Ext}^2_{R \otimes_k R}(R, R)$ and `M` in `D(R)`, the morphism
$\xi \otimes^{\mathbf L}_R M \colon M \to M[2]$ of `D(R)`.

Source statement: "Let $R$ be a finite type $k$-algebra.  The diagonal $R$-bimodule $R$ is an
object of $D(R\otimes_k R)$.  Given $\xi\in\operatorname{Ext}^2_{R\otimes_k R}(R,R)$, there exists
$\xi\colon R\to R[2]$ in $D(R\otimes_k R)$.  For every $M\in D(R)$, tensoring over the right
$R$-action $(-)\otimes^{\mathbf{L}}_R M$ gives $\xi\otimes_R^{\mathbf{L}}M\colon M\to M[2]$ in
$D(R)$.  Here the left $R$-action is fixed, and we use the natural identification
$R\otimes_R^{\mathbf{L}}M\cong M$."

Here `k` is any commutative ring and `R` any commutative `k`-algebra; the tensor product over the
right action is `bimoduleTensor`, the ring form of the integral transform of the source's
"geometric notation"; that it is the derived functor of the tensor product over the right action is
`isIso_bimoduleTensorToRightTensor_app_app`; the identification is `bimoduleTensorDiagonalIso`.  The
geometric description of this morphism is `affineIntegralTransform_map_diagonalExt`. -/
@[paper Lan26l "not:local_action"]
def diagonalExtOperator (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    (M : DerivedCategory (ModuleCat.{u} R)) : M ⟶ M⟦(2 : ℤ)⟧ :=
  diagonalOperator (n := 2) ξ.hom M

end DCAG.CompleteIntersection
