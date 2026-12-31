/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/CoordinateContractionChainData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.CoordinateContractionDegreeOne

/-!
# The Koszul complex of a coordinate

## Main definitions

* `SheafOfModules.TensorExteriorSymmetricAlgebras.coordChain`: the complex of the exterior powers of
  a finite free module with the `j`-th coordinate contraction as differential.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.coordKoszulChainData`: the complex `coordChain` as
  the Koszul complex of the `j`-th projection.

## Main results

* `SheafOfModules.TensorExteriorSymmetricAlgebras.sheafifiedExteriorPieceIso_hom_inv_app`: the
  isomorphism `sheafifiedExteriorPieceIso` and its inverse compose to the identity on sections.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.koszulD_val_app`: the Koszul differential of `A`
  is that of the exterior algebra, along `sheafifiedExteriorPieceIso`.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.koszulD_mul`: the graded Leibniz rule for the
  Koszul differential of `A`.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.tensorToExterior_tensorPieceIso_inv_eq_smul_one`:
  the exterior section of degree zero of a scalar is the product of the scalar with the unit.
* `DCAG.SheafOfModules.coordExteriorFunctional_dual_eq_freeProj`: the `j`-th coordinate functional
  of a finite free module is the `j`-th projection.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.coordChain_d`: the differential of `coordChain` is
  the coordinate contraction.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite

universe v u w

namespace SheafOfModules.TensorExteriorSymmetricAlgebras

/-! ### The graded Leibniz rule for the transported Koszul differential -/

section Leibniz

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {F : SheafOfModules.{w} (toRingCat J Osharp)} (A : TensorExteriorSymmetricAlgebras J F)

/-- The isomorphism `sheafifiedExteriorPieceIso` and its inverse compose to the identity on
sections. -/
theorem sheafifiedExteriorPieceIso_hom_inv_app (n : ℤ) (U : Cᵒᵖ)
    (y : (A.exterior.piece n).val.obj U) :
    (A.sheafifiedExteriorPieceIso n).hom.val.app U
        ((A.sheafifiedExteriorPieceIso n).inv.val.app U y) = y :=
  Eq.trans (SheafOfModules.comp_val_app_apply _ _ U y).symm
    (SheafOfModules.hom_congr_app_apply (A.sheafifiedExteriorPieceIso n).inv_hom_id U y)

/-- The Koszul differential of `A` is that of the exterior algebra, along
`sheafifiedExteriorPieceIso`. -/
theorem koszulD_val_app (ψ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val) {p q : ℤ}
    (h : q + 1 = p) (U : Cᵒᵖ) (z : (A.exterior.piece p).val.obj U) :
    (A.koszulD ψ h).val.app U z =
      (A.sheafifiedExteriorPieceIso q).hom.val.app U
        ((SheafOfModules.koszulD J F ψ h).val.app U
          ((A.sheafifiedExteriorPieceIso p).inv.val.app U z)) :=
  Eq.trans (SheafOfModules.comp_val_app_apply _ _ U z)
    (SheafOfModules.comp_val_app_apply _ _ U _)

/-- The inverse of `sheafifiedExteriorPieceIso` is multiplicative. -/
private theorem sheafifiedExteriorPieceIso_inv_mul (n m : ℤ) (U : Cᵒᵖ)
    (a : (A.exterior.piece n).val.obj U) (b : (A.exterior.piece m).val.obj U) :
    (A.sheafifiedExteriorPieceIso (n + m)).inv.val.app U ((A.exterior.mul n m).app U a b) =
      ((SheafOfModules.sheafifiedExteriorAlgebra J F).mul n m).app U
        ((A.sheafifiedExteriorPieceIso n).inv.val.app U a)
        ((A.sheafifiedExteriorPieceIso m).inv.val.app U b) := by
  conv_lhs => rw [← A.sheafifiedExteriorPieceIso_hom_inv_app n U a,
    ← A.sheafifiedExteriorPieceIso_hom_inv_app m U b, ← A.sheafifiedExteriorPieceIso_mul n m U]
  exact SheafOfModules.iso_inv_hom_app_apply (A.sheafifiedExteriorPieceIso (n + m)) U _

/-- The graded Leibniz rule for the Koszul differential of `A`. -/
theorem koszulD_mul (ψ : PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val)
    (n m : ℤ) (U : Cᵒᵖ)
    (a : (A.exterior.piece n).val.obj U) (b : (A.exterior.piece m).val.obj U) :
    (A.koszulD ψ (show n + m - 1 + 1 = n + m by ring)).val.app U
        ((A.exterior.mul n m).app U a b) =
      DCAG.degCast (F := fun q : ℤ ↦ ((A.exterior.piece q).val.obj U : Type w))
          (by ring : (n - 1) + m = n + m - 1)
          ((A.exterior.mul (n - 1) m).app U
            ((A.koszulD ψ (show n - 1 + 1 = n by ring)).val.app U a) b) +
        (Int.negOnePow n : ℤ) •
          DCAG.degCast (F := fun q : ℤ ↦ ((A.exterior.piece q).val.obj U : Type w))
            (by ring : n + (m - 1) = n + m - 1)
            ((A.exterior.mul n (m - 1)).app U a
              ((A.koszulD ψ (show m - 1 + 1 = m by ring)).val.app U b)) := by
  set a' := (A.sheafifiedExteriorPieceIso n).inv.val.app U a with ha'
  set b' := (A.sheafifiedExteriorPieceIso m).inv.val.app U b with hb'
  have ha : (A.sheafifiedExteriorPieceIso n).hom.val.app U a' = a :=
    A.sheafifiedExteriorPieceIso_hom_inv_app n U a
  have hb : (A.sheafifiedExteriorPieceIso m).hom.val.app U b' = b :=
    A.sheafifiedExteriorPieceIso_hom_inv_app m U b
  rw [A.koszulD_val_app ψ _ U _, A.sheafifiedExteriorPieceIso_inv_mul n m U a b,
    SheafOfModules.koszulD_mul J F ψ (show n - 1 + 1 = n by ring) (show m - 1 + 1 = m by ring)
      (show n + m - 1 + 1 = n + m by ring) (by ring) (by ring) U a' b']
  rw [map_add (ConcreteCategory.hom
    ((A.sheafifiedExteriorPieceIso (n + m - 1)).hom.val.app U))]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [DCAG.gradedCast_eq_degCast (by ring : (n - 1) + m = n + m - 1),
      ← DCAG.degCast_map (fun k ↦ (A.sheafifiedExteriorPieceIso k).hom.val.app U)
        (by ring : (n - 1) + m = n + m - 1),
      A.sheafifiedExteriorPieceIso_mul (n - 1) m U _ b', hb, ← A.koszulD_val_app ψ _ U a]
  · rw [map_zsmul (ConcreteCategory.hom
      ((A.sheafifiedExteriorPieceIso (n + m - 1)).hom.val.app U)) (Int.negOnePow n : ℤ),
      DCAG.gradedCast_eq_degCast (by ring : n + (m - 1) = n + m - 1),
      ← DCAG.degCast_map (fun k ↦ (A.sheafifiedExteriorPieceIso k).hom.val.app U)
        (by ring : n + (m - 1) = n + m - 1),
      A.sheafifiedExteriorPieceIso_mul n (m - 1) U a' _, ha, ← A.koszulD_val_app ψ _ U b]

/-- The exterior section of degree zero of a scalar is the product of the scalar with the unit. -/
theorem tensorToExterior_tensorPieceIso_inv_eq_smul_one
    (φ : F ⟶ SheafOfModules.unit (toRingCat J Osharp)) (U : Cᵒᵖ) (e : F.val.obj U) :
    (A.tensorToExterior.app 0).val.app U
        ((A.tensorPieceIso 0).inv.val.app U (φ.val.app U e)) =
      DCAG.RegularSequence.unitScalar φ U e • A.exterior.one.eval U := by
  have hc : A.tensorPieceZeroIsoUnit.hom.val.app U
      ((A.tensorPieceIso 0).inv.val.app U (φ.val.app U e)) =
        DCAG.RegularSequence.unitScalar φ U e :=
    DCAG.RegularSequence.iso_hom_val_app_inv_val_app (A.tensorPieceIso 0) U (φ.val.app U e)
  rw [← A.tensorPieceZeroIsoUnit_smul_one U _ _ hc, map_smul, A.tensorToExterior.map_one U]

end Leibniz

end SheafOfModules.TensorExteriorSymmetricAlgebras

namespace DCAG.SheafOfModules

/-! ### The coordinate functional is the coordinate projection -/

section Coordinates

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]

/-- The `j`-th coordinate functional of a finite free module is the `j`-th projection. -/
theorem coordExteriorFunctional_dual_eq_freeProj (j : ι) (U : Cᵒᵖ)
    (e : (_root_.SheafOfModules.free (R := toRingCat J Osharp) ι).val.obj U) :
    (coordExteriorFunctional (Osharp := Osharp) j).dual U e =
      (freeProj (S := toRingCat J Osharp) j).val.app U e :=
  rfl

end Coordinates

end DCAG.SheafOfModules

namespace SheafOfModules.TensorExteriorSymmetricAlgebras

/-! ### The coordinate contraction as Koszul chain data -/

section ChainData

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]
  (A : TensorExteriorSymmetricAlgebras J (SheafOfModules.free (R := toRingCat J Osharp) ι))

/-- The complex of the exterior powers of a finite free module with the `j`-th coordinate
contraction as differential. -/
def coordChain (j : ι) : ChainComplex (SheafOfModules.{w} (toRingCat J Osharp)) ℤ where
  X n := A.exterior.piece n
  d p q := if h : q + 1 = p then A.coordKoszulD j h else 0
  shape p q hpq := dite_eq_right (fun h : q + 1 = p ↦ hpq h)
  d_comp_d' p q s hpq hqs := by
    have h1 : q + 1 = p := hpq
    have h2 : s + 1 = q := hqs
    rw [dite_eq_left h1, dite_eq_left h2]
    exact A.coordKoszulD_comp_coordKoszulD_self j h1 h2

/-- The differential of `coordChain` is the coordinate contraction. -/
theorem coordChain_d (j : ι) {p q : ℤ} (h : q + 1 = p) :
    (A.coordChain j).d p q = A.coordKoszulD j h := dite_eq_left h

/-- The complex `coordChain` as the Koszul complex of the `j`-th projection. -/
def coordKoszulChainData (j : ι) :
    DCAG.RegularSequence.KoszulChainData A
      (DCAG.SheafOfModules.freeProj (S := toRingCat J Osharp) j) where
  d n := A.coordKoszulD j (show n - 1 + 1 = n by ring)
  d_mul n m U a b :=
    A.koszulD_mul (DCAG.SheafOfModules.coordExteriorFunctional j) n m U a b
  d_generator U e := by
    rw [A.tensorToExterior_tensorPieceIso_inv_eq_smul_one _ U e]
    refine (A.exteriorPieceZeroIsoUnit_smul_one U _ _ ?_).symm
    refine Eq.trans (A.exteriorPieceZeroIsoUnit_koszulD_exteriorGenerator
      (DCAG.SheafOfModules.coordExteriorFunctional j) U e) ?_
    exact DCAG.SheafOfModules.coordExteriorFunctional_dual_eq_freeProj j U e
  chain := A.coordChain j
  chain_X _ := rfl
  chain_d n :=
    Eq.trans (Eq.trans (Category.id_comp _) (Category.comp_id _))
      (A.coordChain_d j (show n - 1 + 1 = n by ring))

end ChainData

end SheafOfModules.TensorExteriorSymmetricAlgebras

end
