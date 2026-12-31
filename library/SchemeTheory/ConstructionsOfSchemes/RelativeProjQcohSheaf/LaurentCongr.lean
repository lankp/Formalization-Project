/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/LaurentCongr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentPullback

/-!
# Tensor powers of isomorphic invertible modules

Let `L` and `L'` be invertible modules on a scheme `T`.  An isomorphism `e : L ≅ L'` gives
isomorphisms `L^{⊗ n} ≅ (L')^{⊗ n}` for all integers `n`, which are multiplicative.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr.congrIso`: the isomorphisms.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr.congrIso_oneIso`: in degree one the
  isomorphism is `e`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr.congrIso_mul`: the isomorphisms are
  multiplicative.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {T : Scheme.{u}}
  {L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']

/-- The isomorphisms `L^{⊗ n} ≅ (L')^{⊗ n}`.  The argument `e` is not used, but it determines `L`
and `L'`. -/
abbrev CongrCmp (_e : L ≅ L') (n : ℤ) : Type u :=
  (laurent L).piece n ≅ (laurent L').piece n

variable (e : L ≅ L')

/-- The isomorphism `L^{⊗ (n + 1)} ≅ L^{⊗ n} ⊗ L'` given by `e`. -/
def congrClimb (n : ℤ) :
    (laurent L).piece (n + 1) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨T.toRingedSpace.presheaf,
          Presheaf.isSheaf_of_isSheaf_comp _ T.toRingedSpace.presheaf
            (forget₂ CommRingCat RingCat) (isSheafStruct T)⟩).flip.obj L').obj
        ((laurent L).piece n) :=
  (succIso L n).symm ≪≫ MonoidalCategory.whiskerLeftIso ((laurent L).piece n) e

/-- The isomorphism in degree `n + 1` given by one in degree `n`. -/
def congrSucc (n : ℤ) (φ : CongrCmp e n) : CongrCmp e (n + 1) :=
  congrClimb e n ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨T.toRingedSpace.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ T.toRingedSpace.presheaf
          (forget₂ CommRingCat RingCat) (isSheafStruct T)⟩).flip.obj L').mapIso φ ≪≫
    succIso L' n

/-- The isomorphism in degree `n` given by one in degree `n + 1`: the one that corresponds to it
under the equivalence `- ⊗ L'`. -/
def congrPred (n : ℤ) (ψ : CongrCmp e (n + 1)) : CongrCmp e n :=
  haveI : ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨T.toRingedSpace.presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ T.toRingedSpace.presheaf
        (forget₂ CommRingCat RingCat) (isSheafStruct T)⟩).flip.obj L').IsEquivalence :=
    DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor _ _ _
  ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨T.toRingedSpace.presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ T.toRingedSpace.presheaf
        (forget₂ CommRingCat RingCat) (isSheafStruct T)⟩).flip.obj L').preimageIso
    ((congrClimb e n).symm ≪≫ ψ ≪≫ (succIso L' n).symm)

/-- The tensor product of `congrPred e n ψ` with `L'`. -/
private theorem mapIso_congrPred (n : ℤ) (ψ : CongrCmp e (n + 1)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨T.toRingedSpace.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ T.toRingedSpace.presheaf
          (forget₂ CommRingCat RingCat) (isSheafStruct T)⟩).flip.obj L').mapIso
        (congrPred e n ψ) =
      (congrClimb e n).symm ≪≫ ψ ≪≫ (succIso L' n).symm :=
  have : ((DCAG.SheafOfModules.Tensor.sheafTensor ⟨T.toRingedSpace.presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ T.toRingedSpace.presheaf
        (forget₂ CommRingCat RingCat) (isSheafStruct T)⟩).flip.obj L').IsEquivalence :=
    DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor _ _ _
  Iso.ext (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨T.toRingedSpace.presheaf,
    Presheaf.isSheaf_of_isSheaf_comp _ T.toRingedSpace.presheaf
      (forget₂ CommRingCat RingCat) (isSheafStruct T)⟩).flip.obj L').map_preimage _)

/-- The construction `congrSucc` is left inverse to `congrPred`. -/
@[simp] theorem congrSucc_congrPred (n : ℤ) (ψ : CongrCmp e (n + 1)) :
    congrSucc e n (congrPred e n ψ) = ψ := by
  simp only [congrSucc, mapIso_congrPred]
  exact iso_conj_left _ _ _

/-- The isomorphism in degree `0`: the identity. -/
def congrZero : CongrCmp e 0 :=
  Iso.refl _

/-- The isomorphisms in nonnegative degrees, by recursion. -/
def congrIsoNat : (j : ℕ) → CongrCmp e (j : ℤ)
  | 0 => congrZero e
  | j + 1 => congrSucc e (j : ℤ) (congrIsoNat j)

/-- The isomorphisms in negative degrees, by recursion. -/
def congrIsoNeg : (j : ℕ) → CongrCmp e (Int.negSucc j)
  | 0 => congrPred e (Int.negSucc 0) (congrZero e)
  | j + 1 => congrPred e (Int.negSucc (j + 1)) (congrIsoNeg j)

/-- The isomorphism `L^{⊗ n} ≅ (L')^{⊗ n}` given by `e : L ≅ L'`, for every integer `n`. -/
def congrIso : (n : ℤ) → CongrCmp e n
  | Int.ofNat j => congrIsoNat e j
  | Int.negSucc j => congrIsoNeg e j

/-- In degree `j ≥ 0`, the isomorphism is `congrIsoNat e j`. -/
@[simp] theorem congrIso_ofNat (j : ℕ) : congrIso e (j : ℤ) = congrIsoNat e j := rfl

/-- In degree `-(j + 1)`, the isomorphism is `congrIsoNeg e j`. -/
@[simp] theorem congrIso_negSucc (j : ℕ) :
    congrIso e (Int.negSucc j) = congrIsoNeg e j := rfl

/-- In degree `0`, the isomorphism is the identity. -/
theorem congrIso_zero : congrIso e 0 = Iso.refl _ := rfl

/-- The isomorphism in degree `n + 1` is given by that in degree `n`. -/
theorem congrIso_succ (n : ℤ) : congrIso e (n + 1) = congrSucc e n (congrIso e n) := by
  match n with
  | Int.ofNat j => rfl
  | Int.negSucc 0 => exact (congrSucc_congrPred e (Int.negSucc 0) (congrZero e)).symm
  | Int.negSucc (j + 1) =>
      exact (congrSucc_congrPred e (Int.negSucc (j + 1)) (congrIsoNeg e j)).symm

/-- The isomorphisms are compatible with `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}`. -/
theorem congrIso_succIso (n : ℤ) :
    (succIso L n).hom ≫ (congrIso e (n + 1)).hom =
      ((laurent L).piece n ◁ e.hom) ≫ ((congrIso e n).hom ▷ L') ≫ (succIso L' n).hom := by
  rw [congrIso_succ]
  change (succIso L n).hom ≫
      (((succIso L n).inv ≫ ((laurent L).piece n ◁ e.hom)) ≫
        (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨T.toRingedSpace.presheaf,
              Presheaf.isSheaf_of_isSheaf_comp _ T.toRingedSpace.presheaf
                (forget₂ CommRingCat RingCat) (isSheafStruct T)⟩).flip.obj L').map
            (congrIso e n).hom ≫ (succIso L' n).hom)) = _
  refine Eq.trans ?_ (congrArg
    (fun z ↦ ((laurent L).piece n ◁ e.hom) ≫ z ≫ (succIso L' n).hom)
    (bridge_tensorRight T.toRingedSpace.presheaf (isSheafStruct T)
      (congrIso e n).hom L').symm).symm
  simp only [Category.assoc]
  exact Iso.hom_inv_id_assoc (succIso L n) _

/-- In degree one, the isomorphism is `e` whiskered by the unit. -/
theorem congrIso_one :
    (congrIso e 1).hom =
      𝟙_ (SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)) ◁ e.hom := by
  have hsucc : (succIso L 0).hom ≫ (congrIso e (0 + 1)).hom = (congrIso e 1).hom :=
    Category.id_comp _
  have hw : (congrIso e 0).hom ▷ L' = 𝟙 ((laurent L).piece 0 ⊗ L') :=
    MonoidalCategory.id_whiskerRight _ L'
  have hb : 𝟙 ((laurent L).piece 0 ⊗ L') ≫ (succIso L' 0).hom = (succIso L' 0).hom :=
    Category.id_comp _
  have hc : ((laurent L).piece 0 ◁ e.hom) ≫ (succIso L' 0).hom =
      𝟙_ (SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)) ◁ e.hom :=
    Category.comp_id _
  have h := congrIso_succIso e 0
  rw [hsucc] at h
  refine h.trans (Eq.trans (congrArg (fun z ↦ ((laurent L).piece 0 ◁ e.hom) ≫ z)
    (Eq.trans (congrArg (fun w ↦ w ≫ (succIso L' 0).hom) hw) hb)) hc)

/-- The isomorphisms are compatible with `L^{⊗ 1} ≅ L`. -/
theorem congrIso_oneIso :
    (oneIsoL L).hom ≫ e.hom = (congrIso e 1).hom ≫ (oneIsoL L').hom := by
  rw [congrIso_one, oneIsoL_eq_leftUnitor, oneIsoL_eq_leftUnitor]
  exact (MonoidalCategory.leftUnitor_naturality e.hom).symm

/-- The isomorphisms are compatible with those given by equal degrees. -/
theorem congrIso_reindex_inv {n m : ℤ} (h : n = m) :
    (reindexIso L h).inv ≫ (congrIso e n).hom =
      (congrIso e m).hom ≫ (reindexIso L' h).inv := by
  subst h
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- The isomorphisms are compatible with the multiplication in the degrees `n` and `m`. -/
abbrev MulCompat (n m : ℤ) : Prop :=
  (mulIso L n m).hom ≫ (congrIso e (n + m)).hom =
    ((congrIso e n).hom ⊗ₘ (congrIso e m).hom) ≫ (mulIso L' n m).hom

/-- Compatibility in the degrees `n` and `1`. -/
theorem mulCompat_one (n : ℤ) : MulCompat e n 1 := by
  change (mulIso L n 1).hom ≫ _ = _
  rw [mulIso_one_right, mulIso_one_right, Category.assoc, congrIso_succIso,
    ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, congrIso_oneIso]
  simp only [tensorHom_def', Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [whisker_exchange_assoc (congrIso e n).hom (oneIsoL L').hom]

/-- The isomorphism `(L')^{⊗ (n + m)} ⊗ L^{⊗ 1} ≅ (L')^{⊗ (n + (m + 1))}`. -/
def mulTail (n m : ℤ) :
    (laurent L').piece (n + m) ⊗ (laurent L).piece 1 ≅
      (laurent L').piece (n + (m + 1)) :=
  MonoidalCategory.whiskerLeftIso _ (congrIso e 1) ≪≫
    (mulIso L' (n + m) 1 ≪≫ (reindexIso L' (Int.add_assoc n m 1).symm).symm)

/-- The isomorphism `(L^{⊗ n} ⊗ L^{⊗ m}) ⊗ L^{⊗ 1} ≅ L^{⊗ n} ⊗ L^{⊗ (m + 1)}`. -/
def mulHead (n m : ℤ) :
    ((laurent L).piece n ⊗ (laurent L).piece m) ⊗ (laurent L).piece 1 ≅
      (laurent L).piece n ⊗ (laurent L).piece (m + 1) :=
  α_ ((laurent L).piece n) ((laurent L).piece m) ((laurent L).piece 1) ≪≫
    MonoidalCategory.whiskerLeftIso ((laurent L).piece n) (mulIso L m 1)

/-- The morphism `mulHead` is the associator followed by the multiplication of the last two factors.
-/
theorem mulHead_hom (n m : ℤ) :
    (mulHead (L := L) n m).hom =
      (α_ ((laurent L).piece n) ((laurent L).piece m) ((laurent L).piece 1)).hom ≫
        ((laurent L).piece n ◁ (mulIso L m 1).hom) :=
  rfl

/-- The left side of the compatibility in the degrees `n` and `m + 1`, in terms of that in the
degrees `n` and `m`. -/
theorem mulCompat_lhs (n m : ℤ) :
    (α_ ((laurent L).piece n) ((laurent L).piece m) ((laurent L).piece 1)).hom ≫
        ((laurent L).piece n ◁ (mulIso L m 1).hom) ≫
          ((mulIso L n (m + 1)).hom ≫ (congrIso e (n + (m + 1))).hom) =
      (((mulIso L n m).hom ≫ (congrIso e (n + m)).hom) ▷ (laurent L).piece 1) ≫
        (mulTail e n m).hom := by
  rw [← Category.assoc, ← Category.assoc, mulIso_assoc_one]
  simp only [Category.assoc]
  rw [congrIso_reindex_inv, reassoc_of% (mulCompat_one e (n + m))]
  simp only [mulTail, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeftIso_hom,
    Category.assoc, tensorHom_def, MonoidalCategory.comp_whiskerRight]

/-- The right side of the compatibility in the degrees `n` and `m + 1`, in terms of that in the
degrees `n` and `m`. -/
theorem mulCompat_rhs (n m : ℤ) :
    (α_ ((laurent L).piece n) ((laurent L).piece m) ((laurent L).piece 1)).hom ≫
        ((laurent L).piece n ◁ (mulIso L m 1).hom) ≫
          (((congrIso e n).hom ⊗ₘ (congrIso e (m + 1)).hom) ≫
            (mulIso L' n (m + 1)).hom) =
      ((((congrIso e n).hom ⊗ₘ (congrIso e m).hom) ≫ (mulIso L' n m).hom) ▷
          (laurent L).piece 1) ≫
        (mulTail e n m).hom := by
  rw [tensorHom_def' (congrIso e n).hom (congrIso e (m + 1)).hom]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, mulCompat_one e m]
  simp only [mulTail, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeftIso_hom,
    MonoidalCategory.comp_whiskerRight, Category.assoc]
  exact monoidalStep (congrIso e n).hom (congrIso e m).hom (congrIso e 1).hom
    (mulIso L' m 1).hom (mulIso L' n m).hom (mulIso L' n (m + 1)).hom
    (mulIso L' (n + m) 1).hom (reindexIso L' (Int.add_assoc n m 1).symm).inv
    (mulIso_assoc_one L' n m)

/-- Compatibility in the degrees `n` and `m` implies that in the degrees `n` and `m + 1`. -/
theorem mulCompat_succ {n m : ℤ} (h : MulCompat e n m) : MulCompat e n (m + 1) := by
  refine (Iso.cancel_iso_hom_left (mulHead (L := L) n m) _ _).mp ?_
  rw [mulHead_hom]
  simp only [Category.assoc]
  rw [mulCompat_lhs, mulCompat_rhs, h]

/-- Compatibility in the degrees `n` and `m + 1` implies that in the degrees `n` and `m`. -/
theorem mulCompat_of_succ {n m : ℤ} (h : MulCompat e n (m + 1)) : MulCompat e n m := by
  have h2 := congrArg (fun z ↦ (mulHead (L := L) n m).hom ≫ z) h
  rw [mulHead_hom] at h2
  simp only [Category.assoc] at h2
  rw [mulCompat_lhs, mulCompat_rhs] at h2
  have h4 := (Iso.cancel_iso_hom_right _ _ (mulTail e n m)).mp h2
  have : DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T)
      ((laurent L).piece 1) :=
    DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower T.toRingedSpace.presheaf
      (isSheafStruct T) L 1
  exact eq_of_whiskerRight_eq ((laurent L).piece 1) h4

/-- Compatibility in the degrees `n` and `0`. -/
theorem mulCompat_zero (n : ℤ) : MulCompat e n 0 :=
  mulCompat_of_succ e (mulCompat_one e n)

/-- The isomorphisms `L^{⊗ n} ≅ (L')^{⊗ n}` are multiplicative. -/
theorem congrIso_mul (n m : ℤ) : MulCompat e n m := by
  induction m using Int.induction_on with
  | zero => exact mulCompat_zero e n
  | succ i ih => exact mulCompat_succ e ih
  | pred i ih =>
      refine mulCompat_of_succ e (n := n) (m := -(i : ℤ) - 1) ?_
      rwa [sub_add_cancel]

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr
