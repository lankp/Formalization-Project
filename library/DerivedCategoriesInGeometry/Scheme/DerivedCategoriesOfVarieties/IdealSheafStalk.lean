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
# The stalk of an ideal sheaf: one affine open suffices, and the algebra of products

Let `X` be a scheme and `I` an ideal sheaf on `X`, i.e. a family of ideals indexed by the
affine opens of `X` compatible with restriction to basic opens. Its stalk at a point `x`,
`AlgebraicGeometry.IdealSheafData.stalk I x`, is an ideal of the local ring `𝒪_{X,x}`, defined
as the supremum over all affine opens containing `x` of the image of the ideal there. The
supremum is redundant: a single affine open containing `x` computes it, because the two ideals
agree after restriction to a common basic open neighbourhood.

With that in hand, the stalk is a homomorphism for the semiring structure on ideal sheaves —
it takes products to products and powers to powers — and it takes an inverse image ideal sheaf
to the image of the stalk under the map of local rings. Together these compute the stalk of the
ideal sheaf `𝓙 = pr₁^*𝓘 · pr₂^*𝓘'` on a fibre product, and of its powers: at a point `z` of
`X ×_S Y` lying over `x` and `y`, the stalk of `𝓙ⁿ` is the product of the images of `𝓘ₓⁿ` and
of `𝓘'_yⁿ` in `𝒪_z`.

## Main results

* `AlgebraicGeometry.IdealSheafData.stalk_mul` and
  `AlgebraicGeometry.IdealSheafData.stalk_pow`: the stalk of a product, and of a power.

## Implementation notes

That a single affine open computes the stalk is
`stalk_eq_map_germ`, taken from
`SchemeTheory.Divisors.FittingIdeals.Basic`. Given it, `stalk_mul`,
`stalk_pow` and `stalk_comap` are each a rewrite by it at one affine open together with
`Ideal.map_mul`, `Ideal.map_pow` and `Ideal.map_map`; for `stalk_comap` the affine open
downstairs is chosen first and the one upstairs is then taken inside its preimage, so that
`AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isAffineOpen` applies.

## References

* [Stacks Project, Tag 0FZ0](https://stacks.math.columbia.edu/tag/0FZ0)
* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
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
