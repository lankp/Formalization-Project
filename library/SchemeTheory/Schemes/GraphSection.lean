/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import SchemeTheory.Schemes.GraphSection.Defs

/-!
# The graph of a morphism over a base

The graph of a morphism $\phi \colon U \to Y$ over $S$ is the section
$(\operatorname{id}, \phi) \colon U \to U \times_S Y$ of the first projection.

## References

* [Stacks Project, Tag 01KS](https://stacks.math.columbia.edu/tag/01KS)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S U Y : Scheme.{u}} (φ : U ⟶ Y) (b : Y ⟶ S) {a : U ⟶ S} (w : φ ≫ b = a)

@[reassoc (attr := simp)]
theorem graphSection_fst : φ.graphSection b w ≫ pullback.fst a b = 𝟙 U :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem graphSection_snd : φ.graphSection b w ≫ pullback.snd a b = φ :=
  pullback.lift_snd _ _ _

/-- The graph is a closed immersion if the target is separated ([Stacks, Tag 01KS]). -/
instance [IsSeparated b] : IsClosedImmersion (φ.graphSection b w) := by
  have : IsClosedImmersion (φ.graphSection b w ≫ pullback.fst a b) := by
    rw [graphSection_fst]
    infer_instance
  exact .of_comp _ (pullback.fst a b)

end AlgebraicGeometry.Scheme.Hom
