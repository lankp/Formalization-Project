/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/IdealSheafStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.Divisors.FittingIdeals.Basic

/-!
# The stalk of a power of an ideal sheaf

Let `X` be a scheme and `I` an ideal sheaf on `X`, i.e. a family of ideals indexed by the affine
opens of `X` compatible with restriction to basic opens. Its stalk `I.stalk x` at a point `x` is an
ideal of the local ring `𝒪_{X,x}`. The stalk of `Iⁿ` is the `n`-th power of the stalk of `I`,
because one affine open containing `x` computes both
(`AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ`).

## Main results

* `AlgebraicGeometry.IdealSheafData.stalk_pow`: the stalk of a power of an ideal sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.IdealSheafData

variable {X Y S : Scheme.{u}}

/-- An affine open contained in a given open and containing a given point of it. -/
private theorem exists_affineOpen_mem_le (V : X.Opens) (x : X) (hx : x ∈ V) :
    ∃ (U : X.affineOpens), x ∈ U.1 ∧ U.1 ≤ V := by
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hx
  exact ⟨⟨W, hW⟩, hxW, hWV⟩

/-! ### The stalk of a product, of a power, and of an inverse image -/

/-- **The stalk of a power of an ideal sheaf** is the power of the stalk. -/
theorem stalk_pow (I : X.IdealSheafData) (n : ℕ) (x : X) :
    stalk (I ^ n) x = stalk I x ^ n := by
  obtain ⟨U, hx, -⟩ := exists_affineOpen_mem_le ⊤ x trivial
  rw [stalk_eq_map_germ _ x U hx,
    stalk_eq_map_germ I x U hx,
    show (I ^ n).ideal U = I.ideal U ^ n from rfl, Ideal.map_pow]

end AlgebraicGeometry.IdealSheafData

end
