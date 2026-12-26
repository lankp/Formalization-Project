/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.LiftableClosure
import FourierMukai.WeakApproximability.AisleVanishing

/-!
# Retract closure of a nonnegative `Coprod` class

The class `Coprod({G[n] : n ≥ 0})` is closed under direct summands.  The proof reuses the
`ULift ℕ` Eilenberg swindle of `WeakApprox.Proposition48`, but transports the split triangle in
the opposite order, so that only a positive shift is needed.

## Main results

* `FourierMukai.WeakApproximability.mem_coprod_shiftTail_of_retract`: a direct summand of an
  object of `Coprod({G[n] : n ≥ 0})` lies in it.
* `FourierMukai.WeakApproximability.coprod_shiftTail_biprod_eq_of_mem`: adding to `G` a direct
  summand of an object of the class does not change the class.
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A retract of an object of `Coprod (shiftTail G 0)` lies in the same
class, assuming small coproducts in the ambient category. -/
theorem mem_coprod_shiftTail_of_retract {G X Y : C}
    (hcop : ∀ Z : C, HasCoproduct (fun _ : ULift.{w} ℕ => Z))
    (h : Retract X Y) (hY : Coprod.{w} (shiftTail G 0) Y) :
    Coprod.{w} (shiftTail G 0) X := by
  obtain ⟨X', ⟨e⟩⟩ := retract_exists_biprod_complement h
  let _ := hcop (X ⊞ X')
  have hY' : Coprod.{w} (shiftTail G 0) (X ⊞ X') := .of_isoClosure e hY
  let Z : C := ∐ fun _ : ULift.{w} ℕ => X ⊞ X'
  have hZ : Coprod.{w} (shiftTail G 0) Z :=
    Coprod.of_sigma (fun _ : ULift.{w} ℕ => X ⊞ X') (fun _ => hY')
  let eZ : Z ⊞ X ≅ Z := (biprod.braiding Z X) ≪≫ swindleIso X X'
  let T := Triangle.mk (biprod.inl ≫ eZ.hom) (eZ.inv ≫ biprod.snd) 0
  let eT : binaryBiproductTriangle Z X ≅ T :=
    Triangle.isoMk _ _ (Iso.refl Z) eZ (Iso.refl X)
      (by
        change biprod.inl ≫ eZ.hom = 𝟙 Z ≫ (biprod.inl ≫ eZ.hom)
        simp)
      (by
        change (biprod.snd : Z ⊞ X ⟶ X) ≫ 𝟙 X = eZ.hom ≫ (eZ.inv ≫ biprod.snd)
        simp)
      (by
        change (0 : X ⟶ Z⟦(1 : ℤ)⟧) ≫ (shiftFunctor C 1).map (𝟙 Z) =
          𝟙 X ≫ (0 : X ⟶ Z⟦(1 : ℤ)⟧)
        simp)
  have hT : T ∈ distTriang C := isomorphic_distinguished (binaryBiproductTriangle Z X)
    (binaryBiproductTriangle_distinguished Z X) T eT.symm
  exact Coprod.of_extension T.rotate (rot_of_distTriang T hT) hZ
    (coprod_shiftTail_shift (by lia) hZ)

/-- Adjoining a biproduct summand already lying in the class does not change
the class. -/
theorem coprod_shiftTail_biprod_eq_of_mem {G H : C}
    (hcop : ∀ Z : C, HasCoproduct (fun _ : ULift.{w} ℕ => Z))
    (hH : Coprod.{w} (shiftTail G 0) H) :
    Coprod.{w} (shiftTail (G ⊞ H) 0) = Coprod.{w} (shiftTail G 0) := by
  have hGself : Coprod.{w} (shiftTail G 0) G := coprod_shiftTail_self _
  have hGHself : Coprod.{w} (shiftTail (G ⊞ H) 0) (G ⊞ H) := coprod_shiftTail_self _
  have hG : Coprod.{w} (shiftTail (G ⊞ H) 0) G :=
    mem_coprod_shiftTail_of_retract hcop (BinaryBiproduct.bicone G H).retract_left hGHself
  have hGH : Coprod.{w} (shiftTail G 0) (G ⊞ H) :=
    Coprod.of_extension (binaryBiproductTriangle G H)
      (binaryBiproductTriangle_distinguished G H) hGself hH
  apply le_antisymm
  · apply Coprod.le
    rintro X ⟨n, hn, ⟨e⟩⟩
    exact (Coprod.{w} (shiftTail G 0)).prop_of_iso e.symm (coprod_shiftTail_shift hn hGH)
  · apply Coprod.le
    rintro X ⟨n, hn, ⟨e⟩⟩
    exact (Coprod.{w} (shiftTail (G ⊞ H) 0)).prop_of_iso e.symm
      (coprod_shiftTail_shift hn hG)

end FourierMukai.WeakApproximability

#print axioms FourierMukai.WeakApproximability.mem_coprod_shiftTail_of_retract
#print axioms FourierMukai.WeakApproximability.coprod_shiftTail_biprod_eq_of_mem
