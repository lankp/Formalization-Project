/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulOrthogonality/Abstract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Preliminaries.DerivedCategories.Duality.KoszulGeneration.TruncationCriterion
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract
public import Preliminaries.DerivedCategories.BrownRepresentability
import all Preliminaries.DerivedCategories.BrownRepresentability
public import Preliminaries.DerivedCategories.Generators

/-!
# Orthogonality to an object killed by the left adjoint, and invertibility of the unit

Let `L ⊣ R` be an adjunction between pretriangulated categories with `L` triangulated, and let
`K` be an object of the source with `L K = 0`. Think of `L` as restriction `j^*` to an open
subscheme, of `R` as derived direct image `Rj_*`, and of `K` as the Koszul complex on generators
of the ideal cutting out the closed complement, which restricts to zero on the open. This file
proves the equivalence that [Stacks, Tag 09IR] asserts in that geometric situation:

> an object `E` of the source has invertible unit `E ⟶ R (L E)` if and only if it is right
> orthogonal to every shift of `K`.

One implication is formal: `R Y` receives no nonzero map from a shift of `K`, because such a map
is adjoint to a map out of `L (K⟦a⟧) ≅ (L K)⟦a⟧ = 0`, so an object isomorphic to `R (L E)`
through its unit is right orthogonal to the shifts of `K`.

The other implication is the content of the source's proof, and it is **not** formal: it is
reduced here to the single hypothesis

> `hdet` : an object `N` with `L N = 0` which is right orthogonal to all shifts of `K` is zero,

which is where all the commutative algebra of [Stacks, Tag 09IR] lives — the Koszul power
triangles of [Stacks, Tag 0663]/[Stacks, Tag 08E3] together with the affine comparison
`D(A) ≌ D_QCoh(𝒪_{Spec A})` of [Stacks, Tag 06Z0]. Given `hdet` the implication is three steps.
Choose a distinguished triangle `E ⟶ R (L E) ⟶ N ⟶ E⟦1⟧`. Right orthogonality to the shifts of
`K` is a triangulated subcategory, so `N` inherits it from `E` and `R (L E)`. And `L N = 0`,
because `L` of the unit at `E` is a section of the counit at `L E` and so is invertible as soon
as the counit is, which for an open immersion it is. Then `N = 0` by `hdet`, and a distinguished
triangle whose third vertex vanishes has invertible first map.

## Main results

* `CategoryTheory.ObjectProperty.isZero_map_shift_of_isZero_map` — `L` kills the shifts of
  anything it kills.
* `CategoryTheory.ObjectProperty.rightOrthogonal_shiftClosure_singleton_rightAdjoint_obj` —
  nothing in the image of `R` receives a nonzero map from a shift of `K`.
* `CategoryTheory.ObjectProperty.isIso_map_unit_of_isIso_counit` — `L` of the unit is invertible
  wherever the counit is.

## Implementation notes

No `@[stacks]` attribute is attached. Tag 09IR is a statement about the Koszul complex on an
affine scheme; what is proved here is the part of its proof that is independent of the geometry,
with the geometric input isolated as `hdet`. Attaching the tag to any declaration below would
make the dashboard report the whole tag formalized, which it is not.

There is no `HasDerivedCategory` instance anywhere in this file, so no model of the derived
category is chosen; the results apply to the locally small model of
`library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean`, which is the only one at
which
[Stacks, Tag 09IS] and [Stacks, Tag 0A9A] have content (see the implementation notes of
`library/Preliminaries/MoreOnAlgebra/Duality/CompactGeneration.lean`).

The hypothesis on the counit is taken at the single object `L E` rather than as invertibility of
the whole counit, because that is all the argument uses and the geometric input available for it
is pointwise. For an open immersion `j` it says `j^* Rj_*(E|_U) = E|_U`, that is, that `Rj_*` is
fully faithful.

`hdet` is phrased with `IsZero (L.obj N)` rather than with a support condition on `N`, because
that is what the triangle supplies and because it is the model-free form: the geometric statement
"the cohomology sheaves of `N` are supported on the closed complement" is a consequence, not an
input.

## References

* [Stacks Project, Tag 09IR](https://stacks.math.columbia.edu/tag/09IR)
* [Stacks Project, Tag 09IS](https://stacks.math.columbia.edu/tag/09IS)
* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty

/-! ### Orthogonality to the shifts of an object killed by the left adjoint -/

section Shift

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [L.CommShift ℤ]

omit [Preadditive C] in
/-- **A functor commuting with the shift kills the shifts of anything it kills.** If `L K = 0`
then `L (K⟦a⟧) ≅ (L K)⟦a⟧ = 0` for every `a : ℤ`. -/
theorem isZero_map_shift_of_isZero_map {K : C} (hK : IsZero (L.obj K)) (a : ℤ) :
    IsZero (L.obj (K⟦a⟧)) :=
  ((shiftFunctor D a).map_isZero hK).of_iso ((L.commShiftIso (A := ℤ) a).app K)

include adj in
/-- **Nothing in the image of the right adjoint receives a nonzero map from a shift of an object
killed by the left adjoint.** A morphism `K⟦a⟧ ⟶ R Y` corresponds under the adjunction to a
morphism `L (K⟦a⟧) ⟶ Y` out of a zero object, so there is at most one of them. -/
theorem rightOrthogonal_shiftClosure_singleton_rightAdjoint_obj {K : C}
    (hK : IsZero (L.obj K)) (Y : D) :
    ((singleton K).shiftClosure ℤ).rightOrthogonal (R.obj Y) := by
  rw [rightOrthogonal_shiftClosure_ofObj_iff]
  intro _ a f
  exact (DCAG.DerivedTruncation.subsingleton_hom_rightAdjoint_obj_of_isZero adj
    (isZero_map_shift_of_isZero_map hK a) Y).allEq f 0

end Shift

/-! ### The left adjoint applied to the unit -/

section Counit

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

/-- **`L` of the unit is invertible wherever the counit is.** The two are mutually inverse at
`L E` by the triangle identity `L(η_E) ≫ ε_{L E} = 𝟙`. -/
theorem isIso_map_unit_of_isIso_counit (E : C) (hE : IsIso (adj.counit.app (L.obj E))) :
    IsIso (L.map (adj.unit.app E)) := by
  have h : L.map (adj.unit.app E) ≫ adj.counit.app (L.obj E) = 𝟙 _ :=
    adj.left_triangle_components E
  rw [← IsIso.eq_comp_inv] at h
  rw [h]
  infer_instance

end Counit

end CategoryTheory.ObjectProperty

end
