/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DualizingBaseChange/FibreDualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekBounded
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Dualizing
public import Mathlib.AlgebraicGeometry.Fiber
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein

/-!
# The relative dualizing complex restricts to a dualizing complex on each fibre

Let `S` be a Noetherian scheme and let `f : X ⟶ Y` be a flat morphism of
`AlgebraicGeometry.FTS S`, the category of schemes separated and of finite type over `S` of
[Stacks, Tag 0F42]. The relative dualizing complex of `f` is `ω^•_{X/Y} = f^!𝒪_Y`, where `f^!`
is `DCAG.Duality.schemeShriek` ([Stacks, Tag 0A9Y]) and `𝒪_Y` is
`DCAG.Duality.DerivedPushforward.derivedStructureSheaf`; it lies in `D^b_Coh(𝒪_X)` by
[Stacks, Tag 0B6U] part (a),
`DCAG.Duality.derivedCategoryBBounded_upperShriek_derivedStructureSheaf`.

For `y ∈ Y` let `h = f.fiberι y : X_y ⟶ X` be the projection from the scheme-theoretic fibre
`X_y = X ×_Y Spec κ(y)` of `AlgebraicGeometry.Scheme.Hom.fiber`. That `Lh^*ω^•_{X/Y}` is a
dualizing complex on `X_y` is [Stacks, Tag 0BZZ] (Lemma 48.18.4); it is proved, with no
hypothesis beyond flatness, as
`DCAG.Duality.isDualizingComplex_derivedPullback_fibreι_upperShriek_unconditional` in
`StacksFrontier/AlgebraicGeometry/Duality/DualizingBaseChange/FibreDualizingCharts.lean`. This file
provides the objects that statement is written with, and the chart lemmas below.

## Main results

* `DCAG.Duality.relativeDualizingComplexObj` — `ω^•_{X/Y} = f^!𝒪_Y` as an object of `D(𝒪_X)`.
* `DCAG.Duality.isLocallyNoetherian_fibre` — the fibre `X_y` is locally Noetherian.

## Implementation notes

*Noetherianness of `S`.* Situation 48.16.1 takes `S` Noetherian, and the section variable records
it; it is used to form `f^!`, whose construction asks for a quasi-compact quasi-separated base.

*The fibre.* `X_y` is Mathlib's `AlgebraicGeometry.Scheme.Hom.fiber`, so `h` is literally the
source's projection and no cartesian square has to be assumed. The fibre is not placed in
`AlgebraicGeometry.FTS` of anything: `Spec κ(y) ⟶ Y` is of finite type only when `{y}` is closed
([Stacks, Tag 01TB]), whereas `X_y ⟶ Spec κ(y)` is of finite type for every `y` by base change,
and that is what `DCAG.Duality.isLocallyNoetherian_fibre`, proved here, uses.

*The derived categories.* `DCAG.Duality.schemeShriek` lives at the locally small model
`AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`, and so therefore does `Lh^*ω^•_{X/Y}`.
`DCAG.Duality.IsDualizingComplex` carries a free `HasDerivedCategory` binder, so it is read at
that same model and nothing has to be transported. The two derived categories that
`DCAG.Duality.HasDualizingModelOn` seals inside its body, `D(𝒪_U)` and `D(Γ(Z, U))`, are at
`CategoryTheory.HasDerivedCategory.standard`; `DCAG.Duality.HasFieldShriekModelOn` seals the
same two, together with `D(κ)`, so that the two conditions compose.

## References

* [Stacks Project, Tag 0BZZ](https://stacks.math.columbia.edu/tag/0BZZ)
* [Stacks Project, Tag 0BZY](https://stacks.math.columbia.edu/tag/0BZY)
* [Stacks Project, Tag 0B6U](https://stacks.math.columbia.edu/tag/0B6U)
* [Stacks Project, Tag 0AA3](https://stacks.math.columbia.edu/tag/0AA3)
* [Stacks Project, Tag 0AA1](https://stacks.math.columbia.edu/tag/0AA1)
* [Stacks Project, Tag 0A86](https://stacks.math.columbia.edu/tag/0A86)
* [Stacks Project, Tag 0A87](https://stacks.math.columbia.edu/tag/0A87)
* [Stacks Project, Tag 0BZL](https://stacks.math.columbia.edu/tag/0BZL)
* [Stacks Project, Tag 0AWX](https://stacks.math.columbia.edu/tag/0AWX)
* [Stacks Project, Tag 0DW7](https://stacks.math.columbia.edu/tag/0DW7)
* [Stacks Project, Tag 0F42](https://stacks.math.columbia.edu/tag/0F42)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] HasDerivedCategory.standard
attribute [local instance 10000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u w

namespace DCAG.Duality

open DerivedPushforward

/-! ### The fibre of a morphism of `FTS S` is locally Noetherian -/

section Fibre

variable {S : Scheme.{u}} {X Y : AlgebraicGeometry.FTS S}

/-- A morphism of `AlgebraicGeometry.FTS S` is locally of finite type: it is a morphism over `S`
whose source is of finite type over `S`, and finite type descends along a composite. -/
theorem locallyOfFiniteType_left (f : X ⟶ Y) : LocallyOfFiniteType f.left := by
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by
    rw [MorphismProperty.Over.w f]
    exact AlgebraicGeometry.FTS.locallyOfFiniteType_hom X
  exact locallyOfFiniteType_of_comp f.left Y.hom

/-- **The scheme-theoretic fibre of a morphism of `AlgebraicGeometry.FTS S` is locally
Noetherian.** The fibre is of finite type over `Spec κ(y)` because finite type is stable under
base change, and `κ(y)` is a field, hence a Noetherian ring. -/
instance isLocallyNoetherian_fibre (f : X ⟶ Y) (y : Y.left) :
    IsLocallyNoetherian (f.left.fiber y) := by
  have := locallyOfFiniteType_left f
  have : LocallyOfFiniteType (f.left.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyOfFiniteType
      (Limits.pullback.snd f.left (Y.left.fromSpecResidueField y)))
  exact LocallyOfFiniteType.isLocallyNoetherian (f.left.fiberToSpecResidueField y)

end Fibre

/-! ### The relative dualizing complex -/

section Shriek

variable {S : Scheme.{u}} [IsNoetherian S] {X Y : AlgebraicGeometry.FTS S} (f : X ⟶ Y)
  (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left))

/-- The relative dualizing complex `ω^•_{X/Y} = f^!𝒪_Y` of a morphism of
`AlgebraicGeometry.FTS S`, as an object of `D(𝒪_X)`. By [Stacks, Tag 0B6U] part (a) it
lies in `D^b_Coh(𝒪_X)` when `f` is flat and of finite presentation. -/
abbrev relativeDualizingComplexObj : DerivedCategory X.left.Modules :=
  ((schemeShriek f j).obj (derivedStructureSheaf Y.left)).obj

end Shriek

end DCAG.Duality

end
