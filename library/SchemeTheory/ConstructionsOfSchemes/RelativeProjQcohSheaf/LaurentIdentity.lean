/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/LaurentIdentity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonId
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentCongr

/-!
# The pullback of tensor powers along the identity

Let `L` be an invertible module on a scheme `T`.  The isomorphism
`(𝟙 T)^*(L^{⊗ n}) ≅ ((𝟙 T)^*L)^{⊗ n}` is compatible with the isomorphism `(𝟙 T)^* ≅ 𝟭`, for every
integer `n`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity.idCmp`: the isomorphism
  `(𝟙 T)^*L ≅ L`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity.pieceIso_id`: the compatibility.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {T : Scheme.{u}}
  (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The pullback of an invertible module is invertible. -/
instance isInvertiblePullbackModule {T' T : Scheme.{u}} (k : T' ⟶ T)
    (M : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) M] :
    DCAG.SheafOfModules.IsInvertible T'.toRingedSpace.presheaf (isSheafStruct T')
      (pullbackModule k M) :=
  DCAG.PullbackMonoidalSheaf.isInvertible_pullbackFunctor_obj (ringedSpaceHom k) M

/-- The isomorphism `(𝟙 T)^*L ≅ L`. -/
abbrev idCmp : pullbackModule (𝟙 T) L ≅ L :=
  (pullbackIdIso T.toRingedSpace).app L

/-- The isomorphism `(𝟙 T)^*(L^{⊗ n}) ≅ ((𝟙 T)^*L)^{⊗ n}` is compatible with `(𝟙 T)^* ≅ 𝟭` in degree
`n`. -/
abbrev IdCompat (n : ℤ) : Prop :=
  (pieceIso (𝟙 T) L n).hom ≫ (congrIso (idCmp L) n).hom =
    (pullbackIdIso T.toRingedSpace).hom.app ((laurent L).piece n)

/-- The compatibility in degree `0`. -/
private theorem idCompat_zero : IdCompat L 0 := by
  have h : (pieceIso (𝟙 T) L 0).hom ≫ (congrIso (idCmp L) 0).hom =
      (pieceIso (𝟙 T) L 0).hom :=
    Category.comp_id _
  refine h.trans ?_
  exact (pullbackUnitComparison_id T.toRingedSpace).symm

/-- The left side of the compatibility in degree `n + 1`, in terms of that in degree `n`. -/
private theorem idCompat_lhs (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom (𝟙 T))).map (succIso L n).hom ≫
        ((pieceIso (𝟙 T) L (n + 1)).hom ≫ (congrIso (idCmp L) (n + 1)).hom) =
      pullbackTensorComparison (ringedSpaceHom (𝟙 T)) ((laurent L).piece n) L ≫
        ((pullbackModule (𝟙 T) ((laurent L).piece n)) ◁ (idCmp L).hom) ≫
          (((pieceIso (𝟙 T) L n).hom ≫ (congrIso (idCmp L) n).hom) ▷ L) ≫
            (succIso L n).hom := by
  rw [← Category.assoc, pieceIso_succIso]
  simp only [Category.assoc]
  rw [congrIso_succIso, MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc (pieceIso (𝟙 T) L n).hom (idCmp L).hom]

/-- The tensor product of two morphisms, as the second followed by the first, inside a composite. -/
private theorem comp_tensorHom_comp {D : Type*} [Category D] [MonoidalCategory D]
    {A X X' Y Y' Z : D} (c : A ⟶ X ⊗ Y) (a : X ⟶ X') (b : Y ⟶ Y') (s : X' ⊗ Y' ⟶ Z) :
    (c ≫ (a ⊗ₘ b)) ≫ s = c ≫ (X ◁ b) ≫ (a ▷ Y') ≫ s := by
  simp only [tensorHom_def', Category.assoc]

/-- The right side of the compatibility in degree `n + 1`, in terms of that in degree `n`. -/
private theorem idCompat_rhs (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom (𝟙 T))).map (succIso L n).hom ≫
        (pullbackIdIso T.toRingedSpace).hom.app ((laurent L).piece (n + 1)) =
      pullbackTensorComparison (ringedSpaceHom (𝟙 T)) ((laurent L).piece n) L ≫
        ((pullbackModule (𝟙 T) ((laurent L).piece n)) ◁ (idCmp L).hom) ≫
          (((pullbackIdIso T.toRingedSpace).hom.app ((laurent L).piece n)) ▷ L) ≫
            (succIso L n).hom := by
  refine ((pullbackIdIso T.toRingedSpace).hom.naturality (succIso L n).hom).trans ?_
  exact (congrArg (fun z ↦ z ≫ (succIso L n).hom)
    (pullbackTensorComparison_id ((laurent L).piece n) L)).trans (comp_tensorHom_comp _ _ _ _)

/-- The compatibility in degree `n + 1` holds if and only if that in degree `n` does. -/
private theorem idCompat_succ_iff (n : ℤ) : IdCompat L (n + 1) ↔ IdCompat L n := by
  refine (cancel_epi ((pullbackFunctor (ringedSpaceHom (𝟙 T))).map (succIso L n).hom)).symm.trans ?_
  rw [idCompat_lhs, idCompat_rhs]
  rw [cancel_epi, cancel_epi]
  refine (cancel_mono (succIso L n).hom).trans ?_
  let F := (DCAG.SheafOfModules.Tensor.sheafTensor ⟨T.toRingedSpace.presheaf,
    Presheaf.isSheaf_of_isSheaf_comp _ T.toRingedSpace.presheaf
      (forget₂ CommRingCat RingCat) (isSheafStruct T)⟩).flip.obj L
  have : F.IsEquivalence :=
    DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor _ _ _
  refine ⟨fun h5 ↦ F.map_injective ?_, fun h ↦ congrArg (· ▷ L) h⟩
  exact (bridge_tensorRight T.toRingedSpace.presheaf (isSheafStruct T)
      ((pieceIso (𝟙 T) L n).hom ≫ (congrIso (idCmp L) n).hom) L).trans
    (h5.trans (bridge_tensorRight T.toRingedSpace.presheaf (isSheafStruct T)
      ((pullbackIdIso T.toRingedSpace).hom.app ((laurent L).piece n)) L).symm)

/-- The compatibility in degree `n` implies that in degree `n + 1`. -/
private theorem idCompat_succ {n : ℤ} (h : IdCompat L n) : IdCompat L (n + 1) :=
  (idCompat_succ_iff L n).2 h

/-- The compatibility in degree `n + 1` implies that in degree `n`. -/
private theorem idCompat_of_succ {n : ℤ} (h : IdCompat L (n + 1)) : IdCompat L n :=
  (idCompat_succ_iff L n).1 h

/-- The isomorphism `(𝟙 T)^*(L^{⊗ n}) ≅ ((𝟙 T)^*L)^{⊗ n}` is compatible with `(𝟙 T)^* ≅ 𝟭` in every
degree. -/
theorem pieceIso_id (n : ℤ) : IdCompat L n := by
  induction n using Int.induction_on with
  | zero => exact idCompat_zero L
  | succ i ih => exact idCompat_succ L ih
  | pred i ih => exact idCompat_of_succ L (n := -(i : ℤ) - 1) (by rwa [sub_add_cancel])

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentIdentity
