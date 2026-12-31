/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# The integral transform of the residue field of a closed point

## Main definitions

* `DCAG.FieldKernels.baseChangeInclusion`: the morphism $i'$.
* `DCAG.FieldKernels.fibreInclusion`: the base change of the inclusion of a point of the
  first factor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

noncomputable section

namespace DCAG.FieldKernels

section General

variable {S X Y Z : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S) (i : Z ⟶ X)

/-- The base change $i' \colon Z \times_S Y \to X \times_S Y$ of a morphism $i \colon Z \to X$ along
the first projection. -/
def baseChangeInclusion : pullback (i ≫ a) b ⟶ pullback a b :=
  pullback.map (i ≫ a) b a b i (𝟙 Y) (𝟙 S) (by simp) (by simp)

end General

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k))
  (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] {z : X} (hz : IsClosed ({z} : Set X))

/-- For a closed point $z$ of $X$ over an algebraically closed field $k$, the closed immersion
$Y \to X \times_k Y$ onto the fibre of the first projection over $z$ which is a section of the
second projection, `y ↦ (z, y)`. -/
def fibreInclusion : Y ⟶ pullback a b :=
  pullback.lift (b ≫ pointOfClosedPoint a z hz) (𝟙 Y) (by simp)

end AlgClosed

end DCAG.FieldKernels
