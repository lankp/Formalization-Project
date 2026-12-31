/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeDifferentialStalkMap/Kaehler.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Kähler differentials over a quotient of the base ring

## Main definitions

* `DCAG.RelativeDifferentialStalkMap.kaehlerMapEquivOfSurjective`: for rings `R ⟶ S ⟶ B` with `R ⟶
  S` surjective, the isomorphism `Ω[B⁄R] ≃ Ω[B⁄S]`.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace DCAG.RelativeDifferentialStalkMap

variable (R : Type u) (S : Type v) (B : Type w) [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

/-- If `R ⟶ S` is surjective, then `Ω[B⁄R] ⟶ Ω[B⁄S]` is bijective. -/
@[ega "0 20.5.15", ega "0 22.4.5" "more general"]
theorem kaehlerMap_bijective_of_surjective
    (h : Function.Surjective (algebraMap R S)) :
    Function.Bijective (KaehlerDifferential.map R S B B) := by
  refine ⟨?_, KaehlerDifferential.map_surjective R S B⟩
  have hex := KaehlerDifferential.exact_mapBaseChange_map R S B
  have hsub : Subsingleton (KaehlerDifferential R S) :=
    KaehlerDifferential.subsingleton_of_surjective R S h
  rw [← LinearMap.ker_eq_bot, hex.linearMap_ker_eq, LinearMap.range_eq_bot]
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul b y => rw [Subsingleton.elim y 0]; simp
  | add a b ha hb => rw [map_add, ha, hb]; simp

/-- If `R ⟶ S` is surjective, the isomorphism `Ω[B⁄R] ≃ Ω[B⁄S]`. -/
@[ega "0 20.5.15",
  ega "0 20.5.5" "special case",
  ega "0 22.4.5" "more general",
  ega "IV 16.5.10" "special case"]
noncomputable def kaehlerMapEquivOfSurjective
    (h : Function.Surjective (algebraMap R S)) :
    KaehlerDifferential R B ≃ₗ[B] KaehlerDifferential S B :=
  LinearEquiv.ofBijective (KaehlerDifferential.map R S B B)
    (kaehlerMap_bijective_of_surjective R S B h)

/-- The isomorphism `Ω[B⁄R] ≃ Ω[B⁄S]` takes `d b` to `d b`. -/
theorem kaehlerMapEquivOfSurjective_D (h : Function.Surjective (algebraMap R S)) (b : B) :
    kaehlerMapEquivOfSurjective R S B h (KaehlerDifferential.D R B b) =
      KaehlerDifferential.D S B b := by
  change KaehlerDifferential.map R S B B (KaehlerDifferential.D R B b) = _
  rw [KaehlerDifferential.map_D]
  simp

/-- The inverse of `Ω[B⁄R] ≃ Ω[B⁄S]` takes `d b` to `d b`. -/
theorem kaehlerMapEquivOfSurjective_symm_D (h : Function.Surjective (algebraMap R S))
    (b : B) :
    (kaehlerMapEquivOfSurjective R S B h).symm (KaehlerDifferential.D S B b) =
      KaehlerDifferential.D R B b :=
  (LinearEquiv.symm_apply_eq _).2 (kaehlerMapEquivOfSurjective_D R S B h b).symm

end DCAG.RelativeDifferentialStalkMap
