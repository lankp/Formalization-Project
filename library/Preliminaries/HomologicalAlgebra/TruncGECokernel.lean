/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The bottom term of a truncation is a cokernel

## Main definitions

* `CochainComplex.truncGEXIsoCokernel`: the bottom term of the canonical truncation of a complex `F`
  in degrees `≥ n` is the cokernel of `Fⁿ⁻¹ ⟶ Fⁿ`.

## Tags

cochain complex, truncation, cokernel
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C]

/-- The bottom term of the truncation of a complex `F` in degrees `≥ n` is the cokernel of
`Fⁿ⁻¹ → Fⁿ`. -/
noncomputable def truncGEXIsoCokernel (F : CochainComplex C ℤ) (n : ℤ) :
    (F.truncGE n).X n ≅ cokernel (F.d (n - 1) n) :=
  F.truncGEXIsoOpcycles n ≪≫
    IsColimit.coconePointUniqueUpToIso (F.opcyclesIsCokernel (n - 1) n (by simp))
      (colimit.isColimit _)

end CochainComplex
