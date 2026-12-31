/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorPowers/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.SheafInternalHom.Basic
public import Preliminaries.SheavesOfModules.TensorPowers.Monoidal
public import Preliminaries.Categories.Monoidal.TensorPow
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Tensor powers of an invertible sheaf of modules

## Main definitions

* `AlgebraicGeometry.SheafOfModules.unitIso`: the monoidal unit of `SheafOfModules` is the structure
  sheaf.
* `AlgebraicGeometry.SheafOfModules.tensorIso`: the monoidal tensor product of `SheafOfModules` is
  `DCAG.SheafOfModules.Tensor.sheafTensor`.
* `AlgebraicGeometry.SheafOfModules.tensorLeftFunctorIso`: the canonical sheafified tensor functor
  `(DCAG.SheafOfModules.Tensor.sheafTensor _).obj L` is the monoidal `tensorLeft L`.
* `AlgebraicGeometry.SheafOfModules.tensorInverse`: a chosen two-sided tensor inverse of an
  invertible sheaf of modules.
* `AlgebraicGeometry.SheafOfModules.tensorInv`: the inverse of an invertible sheaf of modules.
* `AlgebraicGeometry.SheafOfModules.tensorPow`: the `n`-th tensor power of an invertible sheaf of
  modules.
* `AlgebraicGeometry.SheafOfModules.tensorPowZeroIso`: `L ^⊗ 0` is the structure sheaf.
* `AlgebraicGeometry.SheafOfModules.tensorPowOneIso`: `L ^⊗ 1` is `L`.
* `AlgebraicGeometry.SheafOfModules.tensorPowSuccIso`: `L ^⊗ (n+1) ≅ L ^⊗ n ⊗ L`.
* `AlgebraicGeometry.SheafOfModules.tensorPowAddIso`: the addition law.
* `AlgebraicGeometry.SheafOfModules.tensorPowAddIsoSheaf`: the addition law of the tensor powers for
  the tensor product sheaf.
* `AlgebraicGeometry.SheafOfModules.tensorInvMulIso`: the evaluation isomorphism `L ⊗ L⁻¹ ≅ 𝒪` for
  the chosen inverse.
* `AlgebraicGeometry.SheafOfModules.tensorPowMulNegIso`: `L ^⊗ n ⊗ L ^⊗ (-n) ≅ 𝒪`: the inverse of
  the `n`-th power is the `(-n)`-th power.

## Main results

* `AlgebraicGeometry.SheafOfModules.isInvertible_iff_isEquivalence_tensorLeft`: Invertibility of a
  sheaf of modules is invertibility for the monoidal structure.
* `AlgebraicGeometry.SheafOfModules.tensorPow_natCast`: for `n ≥ 0` the `n`-th tensor power is the
  `n`-fold tensor product of `L`.
* `AlgebraicGeometry.SheafOfModules.isInvertible_tensorPow`: every tensor power of an invertible
  sheaf of modules is invertible.
* `AlgebraicGeometry.SheafOfModules.isInvertible_tensorInv`: the inverse of an invertible sheaf of
  modules is invertible.
* `AlgebraicGeometry.SheafOfModules.isInvertible_tensor`: a tensor product of invertible sheaves of
  modules is invertible.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

universe v u w

open CategoryTheory MonoidalCategory Limits DCAG.SheafOfModules.TensorSheafification
  DCAG.TensorPowers

open DCAG.SheafOfModules (IsInvertible isInvertible_iff_tensorLeftFunctor_isEquivalence)

namespace AlgebraicGeometry.SheafOfModules

section Powers

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (DCAG.ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.braidedCategory
attribute [local implicit_reducible] structureSheaf

/-- The monoidal unit of `SheafOfModules` is the structure sheaf. -/
noncomputable def unitIso :
    𝟙_ (_root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) ≅
      _root_.SheafOfModules.unit (structureSheaf 𝒪 h𝒪) :=
  (DCAG.SheafInternalHom.sheafifyCounitIso 𝒪 h𝒪).app
    (_root_.SheafOfModules.unit (structureSheaf 𝒪 h𝒪))

/-- The monoidal tensor product of `SheafOfModules` is `DCAG.SheafOfModules.Tensor.sheafTensor`. -/
noncomputable def tensorIso (F G : _root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :
    F ⊗ G ≅ (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ (𝒪) (forget₂ CommRingCat RingCat) (h𝒪)⟩).obj
        (F)).obj (G)) :=
  (DCAG.SheafInternalHom.tensorLeftIso 𝒪 h𝒪 F).app G

/-- The canonical sheafified tensor functor `(DCAG.SheafOfModules.Tensor.sheafTensor _).obj L` is
the monoidal `tensorLeft L`. -/
noncomputable def tensorLeftFunctorIso
    (L : _root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj L ≅
      tensorLeft (C := _root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) L :=
  (DCAG.SheafInternalHom.tensorLeftIso 𝒪 h𝒪 L).symm

/-- Invertibility of a sheaf of modules is invertibility for the monoidal structure. -/
theorem isInvertible_iff_isEquivalence_tensorLeft
    (L : _root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :
    IsInvertible 𝒪 h𝒪 L ↔ (tensorLeft L).IsEquivalence :=
  (isInvertible_iff_tensorLeftFunctor_isEquivalence 𝒪 h𝒪 L).trans
    (Functor.isEquivalence_iff_of_iso (tensorLeftFunctorIso 𝒪 h𝒪 L))

variable (L : _root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))

/-- A chosen two-sided tensor inverse of an invertible sheaf of modules. -/
noncomputable def tensorInverse [h : IsInvertible 𝒪 h𝒪 L] : TensorInverse L :=
  let := (isInvertible_iff_isEquivalence_tensorLeft 𝒪 h𝒪 L).mp h
  tensorInverseOfTensorLeft L

/-- The inverse of an invertible sheaf of modules. -/
noncomputable abbrev tensorInv [IsInvertible 𝒪 h𝒪 L] :
    _root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪) :=
  (tensorInverse 𝒪 h𝒪 L).inv

/-- The `n`-th tensor power of an invertible sheaf of modules. -/
noncomputable def tensorPow [IsInvertible 𝒪 h𝒪 L] (n : ℤ) :
    _root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪) :=
  intTensorPow L (tensorInv 𝒪 h𝒪 L) n

/-- For `n ≥ 0` the `n`-th tensor power is the `n`-fold tensor product of `L`. -/
theorem tensorPow_natCast [IsInvertible 𝒪 h𝒪 L] (n : ℕ) :
    tensorPow 𝒪 h𝒪 L (n : ℤ) = MonoidalCategory.tensorPow L n := rfl

/-- `L ^⊗ 0` is the structure sheaf. -/
noncomputable def tensorPowZeroIso [IsInvertible 𝒪 h𝒪 L] :
    tensorPow 𝒪 h𝒪 L 0 ≅ _root_.SheafOfModules.unit (structureSheaf 𝒪 h𝒪) :=
  unitIso 𝒪 h𝒪

/-- `L ^⊗ 1` is `L`. -/
noncomputable def tensorPowOneIso [IsInvertible 𝒪 h𝒪 L] : tensorPow 𝒪 h𝒪 L 1 ≅ L :=
  oneIso L _

/-- `L ^⊗ (n+1) ≅ L ^⊗ n ⊗ L`. -/
noncomputable def tensorPowSuccIso [IsInvertible 𝒪 h𝒪 L] (n : ℤ) :
    tensorPow 𝒪 h𝒪 L (n + 1) ≅ tensorPow 𝒪 h𝒪 L n ⊗ L :=
  (tensorInverse 𝒪 h𝒪 L).succIso n

/-- The addition law. -/
noncomputable def tensorPowAddIso [IsInvertible 𝒪 h𝒪 L] (n m : ℤ) :
    tensorPow 𝒪 h𝒪 L n ⊗ tensorPow 𝒪 h𝒪 L m ≅ tensorPow 𝒪 h𝒪 L (n + m) :=
  (tensorInverse 𝒪 h𝒪 L).addIso n m

/-- The addition law of the tensor powers for the tensor product sheaf. -/
noncomputable def tensorPowAddIsoSheaf [IsInvertible 𝒪 h𝒪 L] (n m : ℤ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ (𝒪) (forget₂ CommRingCat RingCat) (h𝒪)⟩).obj
        ((tensorPow 𝒪 h𝒪 L n))).obj ((tensorPow 𝒪 h𝒪 L m))) ≅
      tensorPow 𝒪 h𝒪 L (n + m) :=
  (tensorIso 𝒪 h𝒪 _ _).symm ≪≫ tensorPowAddIso 𝒪 h𝒪 L n m

/-- Every tensor power of an invertible sheaf of modules is invertible. -/
instance isInvertible_tensorPow [IsInvertible 𝒪 h𝒪 L] (n : ℤ) :
    IsInvertible 𝒪 h𝒪 (tensorPow 𝒪 h𝒪 L n) :=
  (isInvertible_iff_isEquivalence_tensorLeft 𝒪 h𝒪 _).mpr
    ((tensorInverse 𝒪 h𝒪 L).tensorInversePow n).isEquivalence_tensorLeft

/-- The evaluation isomorphism `L ⊗ L⁻¹ ≅ 𝒪` for the chosen inverse. -/
noncomputable def tensorInvMulIso [IsInvertible 𝒪 h𝒪 L] :
    L ⊗ tensorInv 𝒪 h𝒪 L ≅ 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :=
  (tensorInverse 𝒪 h𝒪 L).mulIso

/-- `L ^⊗ n ⊗ L ^⊗ (-n) ≅ 𝒪`: the inverse of the `n`-th power is the `(-n)`-th power. -/
noncomputable def tensorPowMulNegIso [IsInvertible 𝒪 h𝒪 L] (n : ℤ) :
    tensorPow 𝒪 h𝒪 L n ⊗ tensorPow 𝒪 h𝒪 L (-n) ≅
      𝟙_ (_root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :=
  ((tensorInverse 𝒪 h𝒪 L).tensorInversePow n).mulIso

/-- The inverse of an invertible sheaf of modules is invertible. -/
instance isInvertible_tensorInv [IsInvertible 𝒪 h𝒪 L] : IsInvertible 𝒪 h𝒪 (tensorInv 𝒪 h𝒪 L) :=
  (isInvertible_iff_isEquivalence_tensorLeft 𝒪 h𝒪 _).mpr
    (TensorInverse.isEquivalence_tensorLeft
      { inv := L
        mulIso := (tensorInverse 𝒪 h𝒪 L).mulIso'
        mulIso' := (tensorInverse 𝒪 h𝒪 L).mulIso })

/-- A tensor product of invertible sheaves of modules is invertible. -/
instance isInvertible_tensor (N : _root_.SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))
    [IsInvertible 𝒪 h𝒪 L] [IsInvertible 𝒪 h𝒪 N] : IsInvertible 𝒪 h𝒪 (L ⊗ N) :=
  (isInvertible_iff_isEquivalence_tensorLeft 𝒪 h𝒪 _).mpr
    ((tensorInverse 𝒪 h𝒪 L).tensor (tensorInverse 𝒪 h𝒪 N)).isEquivalence_tensorLeft

end Powers

end AlgebraicGeometry.SheafOfModules
