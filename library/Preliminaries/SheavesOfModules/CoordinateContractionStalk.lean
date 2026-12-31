/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/CoordinateContractionStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.CoordinateContractionChainData

/-!
# The coordinate contractions of the Koszul complex on stalks

## Main definitions

* `SheafOfModules.TensorExteriorSymmetricAlgebras.coordKoszulDNat`: the `j`-th coordinate
  contraction from the exterior power of degree `n + 1` to that of degree `n`.

## Main results

* `Koszul.seqDual_single_eq_proj`: the linear form of the `j`-th basis vector is the `j`-th
  coordinate.
* `DCAG.SheafOfModules.unitExteriorFunctional_freeProj`: the linear form of the `j`-th projection of
  a free module is the `j`-th coordinate.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.coordKoszulChainData_dOf`: the differentials of
  `coordKoszulChainData` are the coordinate contractions.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.coordKoszulChainData_dNat`: in degree `n + 1`, the
  differential of `coordKoszulChainData` is the coordinate contraction.
* `SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorKoszulStalkEquiv_stalkLin_coordKoszulD`:
  on stalks, the `j`-th coordinate contraction is the Koszul differential of the `j`-th coordinate.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite TopologicalSpace

namespace Koszul

universe t

/-- The linear form of the `j`-th basis vector is the `j`-th coordinate. -/
theorem seqDual_single_eq_proj {R : Type t} [CommRing R] {r : ℕ} (j : Fin r) :
    Koszul.seqDual (Pi.single j (1 : R)) = LinearMap.proj j := by
  classical
  refine LinearMap.ext fun v ↦ ?_
  rw [Koszul.seqDual_apply,
    Finset.sum_eq_single j (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, mul_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
    Pi.single_eq_same, mul_one]
  rfl

end Koszul

namespace PresheafOfModules.ExteriorFunctional

universe v u w a

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {F : PresheafOfModules.{max w a} (O ⋙ forget₂ _ RingCat)}

/-- Two linear forms on a presheaf of modules are equal if they are equal on sections. -/
theorem ext_dual {φ ψ : ExteriorFunctional.{v, u, w, a} F} (h : φ.dual = ψ.dual) : φ = ψ := by
  obtain ⟨d₁, n₁⟩ := φ
  obtain ⟨d₂, n₂⟩ := ψ
  cases h
  rfl

end PresheafOfModules.ExteriorFunctional

namespace DCAG.SheafOfModules

universe v u w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]

/-- The linear form of the `j`-th projection of a free module is the `j`-th coordinate. -/
theorem unitExteriorFunctional_freeProj (j : ι) :
    unitExteriorFunctional (freeProj (S := toRingCat J Osharp) j) =
      coordExteriorFunctional (Osharp := Osharp) j :=
  PresheafOfModules.ExteriorFunctional.ext_dual
    (funext fun U ↦ LinearMap.ext fun e ↦
      (coordExteriorFunctional_dual_eq_freeProj (Osharp := Osharp) j U e).symm)

end DCAG.SheafOfModules

namespace SheafOfModules.TensorExteriorSymmetricAlgebras

universe v u w

section ChainData

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]
  (A : TensorExteriorSymmetricAlgebras J (SheafOfModules.free (R := toRingCat J Osharp) ι))

/-- The `j`-th coordinate contraction from the exterior power of degree `n + 1` to that of degree
`n`. -/
def coordKoszulDNat (j : ι) (n : ℕ) : A.exteriorPower (n + 1) ⟶ A.exteriorPower n :=
  A.coordKoszulD j (show ((n : ℕ) : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring)

/-- The differentials of `coordKoszulChainData` are the coordinate contractions. -/
theorem coordKoszulChainData_dOf (j : ι) {p q : ℤ} (h : q + 1 = p) :
    (A.coordKoszulChainData j).dOf h = A.coordKoszulD j h := by
  rw [DCAG.RegularSequence.KoszulChainData.dOf_eq_koszulD,
    DCAG.SheafOfModules.unitExteriorFunctional_freeProj, coordKoszulD_eq_koszulD]

/-- In degree `n + 1`, the differential of `coordKoszulChainData` is the coordinate contraction. -/
theorem coordKoszulChainData_dNat (j : ι) (n : ℕ) :
    (A.coordKoszulChainData j).dNat n =
      A.coordKoszulD j (show ((n : ℕ) : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring) :=
  A.coordKoszulChainData_dOf j _

end ChainData

section Stalk

universe u'

variable {X : TopCat.{u'}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u'}}
  [HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u'}]
  [(Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u'}]
  {r : ℕ}
  (A : TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (DCAG.RegularSequence.koszulFreeSheaf Osharp r))

/-- The `j`-th projection of a free module sends the basis to the `j`-th unit vector. -/
theorem freeHomEquiv_freeProj_val (j k : Fin r) :
    ((SheafOfModules.unit
          (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).freeHomEquiv
        (DCAG.SheafOfModules.freeProj
          (S := toRingCat (Opens.grothendieckTopology ↥X) Osharp) (ULift.up j))
        (ULift.up k)).val (op (⊤ : Opens ↥X)) =
      (Pi.single j (1 : ToType (Osharp.obj.obj (op (⊤ : Opens ↥X))))
        : Fin r → ToType (Osharp.obj.obj (op (⊤ : Opens ↥X)))) k := by
  classical
  have h : (SheafOfModules.unit
        (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).freeHomEquiv
      (DCAG.SheafOfModules.freeProj
        (S := toRingCat (Opens.grothendieckTopology ↥X) Osharp) (ULift.up j)) (ULift.up k) =
    (SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).unitHomEquiv
      (if (ULift.up k : ULift.{u'} (Fin r)) = ULift.up j then 𝟙 _ else 0) := by
    rw [DCAG.SheafOfModules.freeProj, Equiv.apply_symm_apply]
  rw [h]
  by_cases hk : k = j
  · subst hk
    rw [ite_eq_left (rfl : (ULift.up k : ULift.{u'} (Fin r)) = ULift.up k)]
    exact (Pi.single_eq_same (M := fun _ ↦ ToType (Osharp.obj.obj (op (⊤ : Opens ↥X)))) k 1).symm
  · rw [ite_eq_right (fun hh ↦ hk (congrArg ULift.down hh))]
    exact (Pi.single_eq_of_ne (M := fun _ ↦ ToType (Osharp.obj.obj (op (⊤ : Opens ↥X)))) hk 1).symm


/-- On stalks, the `j`-th coordinate contraction is the Koszul differential of the `j`-th
coordinate. -/
theorem exteriorKoszulStalkEquiv_stalkLin_coordKoszulD (j : Fin r) (n : ℕ) (x : ↥X)
    (m : ↑(TopCat.Presheaf.stalk (A.exteriorPower (n + 1)).val.presheaf x)) :
    DCAG.SheafOfModules.exteriorKoszulStalkEquiv A n x
        (DCAG.RegularSequence.stalkLin (A.coordKoszulDNat (ULift.up j) n).val x m) =
      Koszul.d (LinearMap.proj j) n
        (DCAG.SheafOfModules.exteriorKoszulStalkEquiv A (n + 1) x m) := by
  classical
  have hseq : (Koszul.seqDual fun k : Fin r ↦
        TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x (Opens.mem_top x)
          ((Pi.single j (1 : ToType (Osharp.obj.obj (op (⊤ : Opens ↥X))))
            : Fin r → ToType (Osharp.obj.obj (op (⊤ : Opens ↥X)))) k)) =
      LinearMap.proj j := by
    refine Eq.trans (congrArg Koszul.seqDual (funext fun k ↦ ?_))
      (Koszul.seqDual_single_eq_proj j)
    exact (Pi.apply_single (fun _ ↦ TopCat.Presheaf.germ Osharp.obj (⊤ : Opens ↥X) x
      (Opens.mem_top x)) (fun _ ↦ map_zero _) j 1 k).trans (by rw [map_one])
  have hd : A.coordKoszulDNat (ULift.up j) n = (A.coordKoszulChainData (ULift.up j)).dNat n :=
    (A.coordKoszulChainData_dNat (ULift.up j) n).symm
  rw [hd, ← hseq]
  exact DCAG.RegularSequence.exteriorKoszulStalkEquiv_stalkLin
    (A.coordKoszulChainData (ULift.up j))
    (fun k ↦ (Pi.single j (1 : ToType (Osharp.obj.obj (op (⊤ : Opens ↥X))))
      : Fin r → ToType (Osharp.obj.obj (op (⊤ : Opens ↥X)))) k)
    (fun k ↦ freeHomEquiv_freeProj_val (Osharp := Osharp) j k) n x m

end Stalk

end SheafOfModules.TensorExteriorSymmetricAlgebras

end
