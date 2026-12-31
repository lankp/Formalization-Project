/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TransformOfPoint.Defs

/-!
# The fibres of the support of the kernel of a Fourier–Mukai equivalence

## Main definitions

* `DCAG.FieldKernels.fibreInclusionSnd`: the morphism $\iota_{y'}'$.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))

section InclusionSnd

variable [LocallyOfFiniteType f₂] {y : Y₂} (hy : IsClosed ({y} : Set Y₂))

/-- The base change $\iota_{y}' \colon Y_1 \to Y_1 \times_k Y_2$ along $p_2$ of the inclusion of a
closed point $y$ of $Y_2$. -/
def fibreInclusionSnd : Y₁ ⟶ pullback f₁ f₂ :=
  fibreInclusion f₂ f₁ hy ≫ (pullbackSymmetry f₂ f₁).hom

end InclusionSnd

end DCAG.FieldKernels
