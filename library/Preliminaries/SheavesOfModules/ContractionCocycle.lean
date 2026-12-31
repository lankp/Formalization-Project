/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/ContractionCocycle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.CoordinateContractionTransport
public import Preliminaries.SheavesOfModules.DifferentialGradedAlgebra

/-!
# The differential of a Koszul complex is the contraction by its linear form

## Main definitions

* `DCAG.SheafOfModules.unitExteriorFunctional`: the linear forms on sections that a morphism `φ : F
  ⟶ 𝒪` gives.

## Main results

* `DCAG.RegularSequence.KoszulChainData.isKoszulDerivation_sheafifiedD`: the differential
  `sheafifiedD` satisfies the graded Leibniz rule.
* `DCAG.RegularSequence.KoszulChainData.dOf_eq_koszulD`: the differential of the exterior powers is
  the contraction by `φ`.
* `DCAG.RegularSequence.KoszulChainData.chain_d_eq_koszulD`: the differential of the Koszul complex
  is the contraction by `φ`.
* `DCAG.RegularSequence.KoszulChainData.coordKoszulD_comp_chain_d_comm`: the contraction by a
  coordinate anticommutes with the differential of the Koszul complex.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
* [Stacks Project, Tag 062L](https://stacks.math.columbia.edu/tag/062L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite

universe v u w

namespace DCAG

/-- The isomorphisms `SheafOfModules.gradedCast` and `DCAG.degCast` of parts in equal degrees agree.
-/
theorem gradedCast_eq_degCast {T : ℤ → Type w} {i j : ℤ} (h : i = j) (x : T i) :
    SheafOfModules.gradedCast T h x = DCAG.degCast (F := T) h x := by
  subst h; rfl

end DCAG

namespace DCAG.SheafOfModules

/-! ### The functional attached to a morphism into the structure sheaf -/

section UnitFunctional

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  {F : _root_.SheafOfModules.{w} (toRingCat J Osharp)}

/-- The linear forms on sections that a morphism `φ : F ⟶ 𝒪` gives. -/
def unitExteriorFunctional (φ : F ⟶ _root_.SheafOfModules.unit (toRingCat J Osharp)) :
    PresheafOfModules.ExteriorFunctional.{v, u, w, w} F.val where
  dual U :=
    { toFun := DCAG.RegularSequence.unitScalar φ U
      map_add' := fun x y ↦ (φ.val.app U).hom.map_add x y
      map_smul' := fun r x ↦ (φ.val.app U).hom.map_smul r x }
  naturality _ m := (PresheafOfModules.naturality_apply φ.val _ m).symm

end UnitFunctional

end DCAG.SheafOfModules

namespace SheafOfModules.TensorExteriorSymmetricAlgebras

/-! ### The comparison of the realized exterior algebra with a bundle's -/

section Comparison

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {F : SheafOfModules.{w} (toRingCat J Osharp)} (A : TensorExteriorSymmetricAlgebras J F)

/-- The exterior power `⋀^n F` as the sheafification of that of the sections. -/
def sheafifiedExteriorPieceIso (n : ℤ) :
    (sheafifiedExteriorAlgebra J F).piece n ≅ A.exterior.piece n :=
  A.exterior_isExteriorAlgebra.sheafifiedPieceIso n

/-- The isomorphism `sheafifiedExteriorPieceIso` is compatible with `F ⟶ ⋀^1 F`. -/
theorem sheafifiedExteriorPieceIso_generator :
    sheafifiedExteriorGenerator J F ≫ (A.sheafifiedExteriorPieceIso 1).hom =
      A.exteriorGenerator :=
  A.exterior_isExteriorAlgebra.sheafifiedPieceIso_generator

/-- The isomorphism `sheafifiedExteriorPieceIso` is multiplicative. -/
theorem sheafifiedExteriorPieceIso_mul (i j : ℤ) (U : Cᵒᵖ)
    (x : ((sheafifiedExteriorAlgebra J F).piece i).val.obj U)
    (y : ((sheafifiedExteriorAlgebra J F).piece j).val.obj U) :
    ((A.sheafifiedExteriorPieceIso (i + j)).hom).val.app U
        (((sheafifiedExteriorAlgebra J F).mul i j).app U x y) =
      (A.exterior.mul i j).app U (((A.sheafifiedExteriorPieceIso i).hom).val.app U x)
        (((A.sheafifiedExteriorPieceIso j).hom).val.app U y) :=
  A.exterior_isExteriorAlgebra.sheafifiedPieceIso_mul i j U x y

/-- The isomorphism `sheafifiedExteriorPieceIso` sends `1` to `1`. -/
theorem sheafifiedExteriorPieceIso_one (U : Cᵒᵖ) :
    ((A.sheafifiedExteriorPieceIso 0).hom).val.app U
        ((sheafifiedExteriorAlgebra J F).one.eval U) = A.exterior.one.eval U :=
  A.exterior_isExteriorAlgebra.sheafifiedPieceIso_one U

/-- The inverse of `sheafifiedExteriorPieceIso` sends `1` to `1`. -/
theorem sheafifiedExteriorPieceIso_inv_one (U : Cᵒᵖ) :
    ((A.sheafifiedExteriorPieceIso 0).inv).val.app U (A.exterior.one.eval U) =
      (sheafifiedExteriorAlgebra J F).one.eval U :=
  Eq.trans
    (congrArg ((A.sheafifiedExteriorPieceIso 0).inv.val.app U)
      (A.sheafifiedExteriorPieceIso_one U).symm)
    (SheafOfModules.iso_inv_hom_app_apply (A.sheafifiedExteriorPieceIso 0) U _)

/-- The isomorphism `sheafifiedExteriorPieceIso` is injective on sections. -/
theorem sheafifiedExteriorPieceIso_hom_app_injective (n : ℤ) (U : Cᵒᵖ)
    {a b : ((sheafifiedExteriorAlgebra J F).piece n).val.obj U}
    (hab : (A.sheafifiedExteriorPieceIso n).hom.val.app U a =
      (A.sheafifiedExteriorPieceIso n).hom.val.app U b) : a = b :=
  Eq.trans (SheafOfModules.iso_inv_hom_app_apply (A.sheafifiedExteriorPieceIso n) U a).symm
    (Eq.trans (congrArg ((A.sheafifiedExteriorPieceIso n).inv.val.app U) hab)
      (SheafOfModules.iso_inv_hom_app_apply (A.sheafifiedExteriorPieceIso n) U b))

end Comparison

end SheafOfModules.TensorExteriorSymmetricAlgebras

namespace DCAG.RegularSequence.KoszulChainData

/-! ### The chain data's differential, transported onto the realized exterior algebra -/

section Transport

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {F : SheafOfModules.{w} (toRingCat J Osharp)}
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras J F}
  {φ : F ⟶ SheafOfModules.unit (toRingCat J Osharp)} (K : KoszulChainData A φ)

/-- The differential from degree `p` to degree `q`, for `q + 1 = p`. -/
def dOf {p q : ℤ} (h : q + 1 = p) : A.exterior.piece p ⟶ A.exterior.piece q :=
  K.d p ≫ eqToHom (congrArg A.exterior.piece (show p - 1 = q by lia))

/-- The differential `dOf` from degree `n` is `K.d n`. -/
theorem dOf_eq_d {n : ℤ} (h : n - 1 + 1 = n) : K.dOf h = K.d n := by
  simp [dOf]

/-- The differential on the sheafification of the exterior algebra of the sections. -/
def sheafifiedD {p q : ℤ} (h : q + 1 = p) :
    (SheafOfModules.sheafifiedExteriorAlgebra J F).piece p ⟶
      (SheafOfModules.sheafifiedExteriorAlgebra J F).piece q :=
  (A.sheafifiedExteriorPieceIso p).hom ≫ K.dOf h ≫ (A.sheafifiedExteriorPieceIso q).inv

/-- The isomorphism `sheafifiedExteriorPieceIso` commutes with the differentials. -/
theorem sheafifiedD_comp_hom {p q : ℤ} (h : q + 1 = p) :
    K.sheafifiedD h ≫ (A.sheafifiedExteriorPieceIso q).hom =
      (A.sheafifiedExteriorPieceIso p).hom ≫ K.dOf h := by
  simp [sheafifiedD]

/-- The isomorphism `sheafifiedExteriorPieceIso` commutes with the differentials on sections. -/
theorem hom_app_sheafifiedD {p q : ℤ} (h : q + 1 = p) (U : Cᵒᵖ)
    (z : ((SheafOfModules.sheafifiedExteriorAlgebra J F).piece p).val.obj U) :
    (A.sheafifiedExteriorPieceIso q).hom.val.app U ((K.sheafifiedD h).val.app U z) =
      (K.dOf h).val.app U ((A.sheafifiedExteriorPieceIso p).hom.val.app U z) :=
  Eq.trans (SheafOfModules.comp_val_app_apply _ _ U z).symm
    (Eq.trans (SheafOfModules.hom_congr_app_apply (K.sheafifiedD_comp_hom h) U z)
      (SheafOfModules.comp_val_app_apply _ _ U z))

/-- The isomorphism `sheafifiedExteriorPieceIso` commutes with `sheafifiedD` and `K.d n`. -/
private theorem hom_app_sheafifiedD_d {n : ℤ} (h : n - 1 + 1 = n) (U : Cᵒᵖ)
    (z : ((SheafOfModules.sheafifiedExteriorAlgebra J F).piece n).val.obj U) :
    (A.sheafifiedExteriorPieceIso (n - 1)).hom.val.app U ((K.sheafifiedD h).val.app U z) =
      (K.d n).val.app U ((A.sheafifiedExteriorPieceIso n).hom.val.app U z) :=
  Eq.trans (K.hom_app_sheafifiedD h U z)
    (congrArg (fun t ↦ (t.val.app U) ((A.sheafifiedExteriorPieceIso n).hom.val.app U z))
      (K.dOf_eq_d h))

/-- The differential `sheafifiedD` on sections. -/
theorem sheafifiedD_app {p q : ℤ} (h : q + 1 = p) (U : Cᵒᵖ)
    (z : ((SheafOfModules.sheafifiedExteriorAlgebra J F).piece p).val.obj U) :
    (K.sheafifiedD h).val.app U z =
      (A.sheafifiedExteriorPieceIso q).inv.val.app U
        ((K.dOf h).val.app U ((A.sheafifiedExteriorPieceIso p).hom.val.app U z)) :=
  Eq.trans (SheafOfModules.comp_val_app_apply _ _ U z)
    (SheafOfModules.comp_val_app_apply _ _ U _)

/-- The differential `sheafifiedD` satisfies the graded Leibniz rule. -/
theorem isKoszulDerivation_sheafifiedD :
    SheafOfModules.IsKoszulDerivation J F (fun _ _ h ↦ K.sheafifiedD h) := by
  intro p q p' q' n hp hq hn hA hB U x y
  obtain rfl : p' = p - 1 := by lia
  obtain rfl : q' = q - 1 := by lia
  obtain rfl : n = p + q - 1 := by lia
  refine A.sheafifiedExteriorPieceIso_hom_app_injective (p + q - 1) U ?_
  refine Eq.trans (K.hom_app_sheafifiedD_d hn U _) ?_
  refine Eq.trans (congrArg ((K.d _).val.app U)
    (A.sheafifiedExteriorPieceIso_mul p q U x y)) ?_
  refine Eq.trans (K.d_mul p q U _ _) ?_
  refine Eq.symm (Eq.trans (map_add
    (ConcreteCategory.hom ((A.sheafifiedExteriorPieceIso (p + q - 1)).hom.val.app U)) _ _) ?_)
  refine congrArg₂ (· + ·) ?_ ?_
  · refine ((congrArg ((A.sheafifiedExteriorPieceIso (p + q - 1)).hom.val.app U)
      (DCAG.gradedCast_eq_degCast hA _)).trans (DCAG.degCast_map (fun k ↦
        (A.sheafifiedExteriorPieceIso k).hom.val.app U) hA _).symm).trans (congrArg _ ?_)
    refine Eq.trans (A.sheafifiedExteriorPieceIso_mul (p - 1) q U _ y) ?_
    exact congrArg (fun t ↦ (A.exterior.mul (p - 1) q).app U t
      ((A.sheafifiedExteriorPieceIso q).hom.val.app U y))
      (K.hom_app_sheafifiedD_d hp U x)
  · refine Eq.trans (map_zsmul
      (ConcreteCategory.hom ((A.sheafifiedExteriorPieceIso (p + q - 1)).hom.val.app U))
      (Int.negOnePow p : ℤ) _) ?_
    refine congrArg (fun t ↦ (Int.negOnePow p : ℤ) • t) ?_
    refine ((congrArg ((A.sheafifiedExteriorPieceIso (p + q - 1)).hom.val.app U)
      (DCAG.gradedCast_eq_degCast hB _)).trans (DCAG.degCast_map (fun k ↦
        (A.sheafifiedExteriorPieceIso k).hom.val.app U) hB _).symm).trans (congrArg _ ?_)
    refine Eq.trans (A.sheafifiedExteriorPieceIso_mul p (q - 1) U x _) ?_
    exact congrArg ((A.exterior.mul p (q - 1)).app U
      ((A.sheafifiedExteriorPieceIso p).hom.val.app U x))
      (K.hom_app_sheafifiedD_d hq U y)

/-- The differential `sheafifiedD` sends a section `e` of `F` to `φ(e)`. -/
theorem sheafifiedD_generator (U : Cᵒᵖ) (e : F.val.obj U) :
    (SheafOfModules.sheafifiedExteriorPieceZeroIso J F).hom.val.app U
        ((K.sheafifiedD (show (0 : ℤ) + 1 = 1 by norm_num)).val.app U
          ((SheafOfModules.sheafifiedExteriorGenerator J F).val.app U e)) =
      (DCAG.SheafOfModules.unitExteriorFunctional φ).dual U e := by
  have hgen : (A.sheafifiedExteriorPieceIso 1).hom.val.app U
      ((SheafOfModules.sheafifiedExteriorGenerator J F).val.app U e) =
        A.exteriorGenerator.val.app U e :=
    Eq.trans (SheafOfModules.comp_val_app_apply _ _ U e).symm
      (SheafOfModules.hom_congr_app_apply A.sheafifiedExteriorPieceIso_generator U e)
  have hval : (K.sheafifiedD (show (0 : ℤ) + 1 = 1 by norm_num)).val.app U
      ((SheafOfModules.sheafifiedExteriorGenerator J F).val.app U e) =
        DCAG.RegularSequence.unitScalar φ U e •
          (SheafOfModules.sheafifiedExteriorAlgebra J F).one.eval U := by
    refine Eq.trans (K.sheafifiedD_app _ U _) ?_
    refine Eq.trans (congrArg ((A.sheafifiedExteriorPieceIso 0).inv.val.app U)
      (Eq.trans (congrArg (fun t ↦ (t.val.app U)
          ((A.sheafifiedExteriorPieceIso 1).hom.val.app U
            ((SheafOfModules.sheafifiedExteriorGenerator J F).val.app U e)))
        (K.dOf_eq_d (show (1 : ℤ) - 1 + 1 = 1 by ring)))
        (Eq.trans (congrArg ((K.d 1).val.app U) hgen) (K.d_exteriorGenerator U e)))) ?_
    exact Eq.trans
      (map_smul (ConcreteCategory.hom ((A.sheafifiedExteriorPieceIso 0).inv.val.app U))
        (DCAG.RegularSequence.unitScalar φ U e) _)
      (congrArg (fun t ↦ DCAG.RegularSequence.unitScalar φ U e • t)
        (A.sheafifiedExteriorPieceIso_inv_one U))
  have hkos := SheafOfModules.koszulD_exteriorGenerator J F
    (DCAG.SheafOfModules.unitExteriorFunctional φ) U e
  exact Eq.trans (congrArg
    ((SheafOfModules.sheafifiedExteriorPieceZeroIso J F).hom.val.app U)
    (Eq.trans hval (SheafOfModules.GradedAlgebra.eq_smul_one_of_isoUnit
      (SheafOfModules.sheafifiedExteriorAlgebra J F)
      (SheafOfModules.sheafifiedExteriorPieceZeroIso J F)
      (SheafOfModules.sheafifiedExteriorPieceZeroIso_one J F) U _ _ hkos))) hkos

/-- The differential `sheafifiedD` is the contraction by `φ`. -/
theorem sheafifiedD_eq_koszulD {p q : ℤ} (h : q + 1 = p) :
    K.sheafifiedD h =
      SheafOfModules.koszulD J F (DCAG.SheafOfModules.unitExteriorFunctional φ) h :=
  SheafOfModules.koszulD_unique J F (DCAG.SheafOfModules.unitExteriorFunctional φ)
    (fun _ _ h ↦ K.sheafifiedD h) (fun U e ↦ K.sheafifiedD_generator U e)
    K.isKoszulDerivation_sheafifiedD h

/-! ### The differential of the chain data is a Koszul differential -/

/-- The differential of the exterior powers is the contraction by `φ`. -/
theorem dOf_eq_koszulD {p q : ℤ} (h : q + 1 = p) :
    K.dOf h = A.koszulD (DCAG.SheafOfModules.unitExteriorFunctional φ) h := by
  have hcomp := K.sheafifiedD_eq_koszulD h
  rw [SheafOfModules.TensorExteriorSymmetricAlgebras.koszulD,
    SheafOfModules.GradedAlgebra.IsExteriorAlgebra.koszulD, ← hcomp, sheafifiedD,
    SheafOfModules.TensorExteriorSymmetricAlgebras.sheafifiedExteriorPieceIso,
    SheafOfModules.TensorExteriorSymmetricAlgebras.sheafifiedExteriorPieceIso]
  simp

/-- The differential of the Koszul complex is the contraction by `φ`. -/
theorem chain_d_eq_koszulD {p q : ℤ} (h : q + 1 = p) :
    K.chain.d p q = K.koszulD (DCAG.SheafOfModules.unitExteriorFunctional φ) h := by
  obtain rfl : q = p - 1 := by lia
  have hd := K.chain_d p
  rw [KoszulChainData.koszulD, ← K.dOf_eq_koszulD h, K.dOf_eq_d h, ← hd]
  simp [chainXIso]

end Transport

/-! ### The coordinate contractions are cocycles -/

section Cocycle

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]
  {A : SheafOfModules.TensorExteriorSymmetricAlgebras J
    (SheafOfModules.free (R := toRingCat J Osharp) ι)}
  {φ : SheafOfModules.free (R := toRingCat J Osharp) ι ⟶
    SheafOfModules.unit (toRingCat J Osharp)} (K : KoszulChainData A φ)

/-- The contraction by a coordinate anticommutes with the differential of the Koszul complex. -/
theorem coordKoszulD_comp_chain_d_comm (j : ι) {p q r : ℤ} (h : q + 1 = p) (h' : r + 1 = q) :
    K.coordKoszulD j h ≫ K.chain.d q r = -(K.chain.d p q ≫ K.coordKoszulD j h') := by
  rw [K.chain_d_eq_koszulD h, K.chain_d_eq_koszulD h']
  exact K.koszulD_comp_coordKoszulD_comm j _ h h'

end Cocycle

end DCAG.RegularSequence.KoszulChainData

end
