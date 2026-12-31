/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreDimensionBaseChange/TrdegLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing

/-!
# Points with a zero-dimensional local ring

A point of a scheme whose local ring has Krull dimension zero has no generalization but itself.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A point whose local ring is zero-dimensional has no proper generalisations. -/
public lemma eq_of_specializes_of_ringKrullDim_stalk_eq_zero {Y : Scheme.{u}} {a b : Y}
    (hab : a ⤳ b) (hb : ringKrullDim (Y.presheaf.stalk b) = 0) : a = b := by
  have hcb : Order.coheight b = 0 := by
    rw [ringKrullDim_stalk_eq_coheight] at hb
    exact WithBot.coe_eq_coe.mp hb
  exact (hab.antisymm (Scheme.le_iff_specializes.mp
    ((Order.coheight_eq_zero.mp hcb) (Scheme.le_iff_specializes.mpr hab)))).eq

end AlgebraicGeometry
