/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorKFlatOneSided.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorCoproducts
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorFlatVanishing

/-!
# The derived tensor product with one K-flat complex

Let `A` be a monoidal abelian category in which every complex has a quasi-isomorphism from a K-flat
one. If `P` is a K-flat complex, then `Q(P) ⊗^L Q(K) ≅ Q(P ⊗ K)` for every complex `K`.

## Main definitions

* `CochainComplex.KFlatMonoidal.derivedTensorLeftKFlatIso`: the isomorphism.

## References

* [Stacks Project, Tag 06YN](https://stacks.math.columbia.edu/tag/06YN)
* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Localization

universe w v u d

namespace CategoryTheory.Limits

/-- A retract of a zero object is zero. -/
theorem isZero_of_retract {C : Type*} [Category* C] [Limits.HasZeroMorphisms C] {A B : C}
    (ret : Retract A B) (hB : IsZero B) : IsZero A := by
  rw [IsZero.iff_id_eq_zero, ← ret.retract, hB.eq_zero_of_tgt ret.i, zero_comp]

end CategoryTheory.Limits

namespace CochainComplex.KFlatMonoidal

open CochainComplex.KFlatBifunctor

variable (A : Type u) [Category.{v} A] [Abelian A] [MonoidalCategory A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ (X₁ X₂ : GradedObject ℤ A), GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

attribute [local instance] homotopyMonoidal homotopyBraided

section Braided

variable [HasDerivedCategory.{w} A] [BraidedCategory (CochainComplex A ℤ)]
  (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
      CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) P ∧ QuasiIso f)

include hres in
/-- The isomorphism `Q(P) ⊗^L Q(K) ≅ Q(P ⊗ K)` for a K-flat complex `P` and any complex `K`. -/
def derivedTensorLeftKFlatIso {P : CochainComplex A ℤ}
    (hP : CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) P) (K : CochainComplex A ℤ) :
    letI := derivedMonoidal A hres
    DerivedCategory.Q.obj P ⊗ DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj (P ⊗ K) :=
  letI := kFlatQ_isLocalization (curriedTensor A) hres
  letI := derivedMonoidal A hres
  ((derivedLocalizedTensor A).mapIso (derivedQIso A P)).symm.app (DerivedCategory.Q.obj K) ≪≫
    (derivedTensorLeftLiftIso A hP).symm.app (DerivedCategory.Q.obj K) ≪≫
      (Localization.Lifting.iso (DerivedCategory.Q (C := A))
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (tensorLeft P ⋙ DerivedCategory.Q) (derivedTensorLeftLift A hP)).app K

include hres in
/-- If `P` is K-flat and `P ⊗ K` is zero, then so is the derived tensor product of `P` and `K`. -/
theorem isZero_derivedTensor_of_isZero_of_kFlat_left {P K : CochainComplex A ℤ}
    (hP : CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) P)
    (hz : IsZero (P ⊗ K)) :
    letI := derivedMonoidal A hres
    IsZero (DerivedCategory.Q.obj P ⊗ DerivedCategory.Q.obj K) :=
  let := derivedMonoidal A hres
  (Functor.map_isZero DerivedCategory.Q hz).of_iso
    (derivedTensorLeftKFlatIso A hres hP K)

end Braided

section Symmetric

variable [HasDerivedCategory.{w} A] [SymmetricCategory (CochainComplex A ℤ)]
  (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
      CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) P ∧ QuasiIso f)

include hres in
/-- If `P` is K-flat and `K ⊗ P` is zero, then so is the derived tensor product of `K` and `P`. -/
theorem isZero_derivedTensor_of_isZero_of_kFlat_right {P K : CochainComplex A ℤ}
    (hP : CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) P)
    (hz : IsZero (K ⊗ P)) :
    letI := derivedMonoidal A hres
    letI := derivedSymmetric A hres
    IsZero (DerivedCategory.Q.obj K ⊗ DerivedCategory.Q.obj P) :=
  let := derivedMonoidal A hres
  let := derivedSymmetric A hres
  (isZero_derivedTensor_of_isZero_of_kFlat_left A hres hP (hz.of_iso (β_ P K))).of_iso
    (β_ (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj P))

end Symmetric

end CochainComplex.KFlatMonoidal

namespace DCAG.SheafOfModules.DerivedMonoidal

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasDerivedCategory.{d} (Mod R)]

/-- If `N` is flat and the tensor product of `M` and `N` is zero, then so is the derived tensor
product of the modules in degree zero. -/
theorem isZero_derivedTensorSingle_of_isZero_tensorObj_right (M N : Mod R)
    (hN : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := R) N)
    (h : IsZero (MonoidalCategory.tensorObj (C := Mod R) M N)) :
    letI := derivedMonoidal R
    letI := derivedSymmetric R
    IsZero (MonoidalCategory.tensorObj
      ((DerivedCategory.singleFunctor (Mod R) 0).obj M)
      ((DerivedCategory.singleFunctor (Mod R) 0).obj N)) :=
  CochainComplex.KFlatMonoidal.isZero_derivedTensor_of_isZero_of_kFlat_right (Mod R)
    (exists_kFlat_resolution R)
    (DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat R N hN 0)
    (isZero_tensorObj_single_of_isZero R M N h)

end DCAG.SheafOfModules.DerivedMonoidal

end
