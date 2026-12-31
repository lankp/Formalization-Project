/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Defs
import Mathlib.AlgebraicGeometry.FunctionField
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Basic

/-!
# The first projection of the generic point of a graph
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

namespace DCAG.FieldKernels

section FunctionField

variable {U Y₁ Y₂ : Scheme.{u}} [AlgebraicGeometry.IsIntegral U] [AlgebraicGeometry.IsIntegral Y₁]
  (i : U ⟶ Y₁) (φ : U ⟶ Y₂) [IsOpenImmersion i] [IsOpenImmersion φ]
variable {S : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i φ} (w : φ ≫ f₂ = i ≫ f₁)

omit [IsOpenImmersion φ] in
/-- The projections of $v_0$ are $\xi_1$ and $\xi_2$. -/
theorem genericPoint_eq_fst_graphMap :
    genericPoint Y₁ = pullback.fst f₁ f₂ (graphMap w (genericPoint U)) :=
  (genericPoint_eq_of_isOpenImmersion i).symm.trans (fst_graphMap_apply w _).symm

end FunctionField

end DCAG.FieldKernels
