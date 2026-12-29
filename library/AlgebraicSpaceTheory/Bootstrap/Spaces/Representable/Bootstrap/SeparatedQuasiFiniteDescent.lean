/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Representable/Bootstrap/SeparatedQuasiFiniteDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Pullback
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.FlatChartDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiFiniteFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentabilityCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SeparatedFpqcLocalAtTarget

/-!
# Descending separatedness and local quasi-finiteness along a flat cover of sheaves

Let `S` be a scheme contained in a big fppf site `B` and let

```
E --a--> F
|        |
f        g
↓        ↓
H --b--> G
```

be a cartesian square of presheaves on the big fppf site of `S`.  If the right-hand column
`g` is representable by algebraic spaces, surjective, flat and locally of finite
presentation, then the two scheme-valued base changes of `b` and of `a` differ by an fppf
covering: the base change of `g` along a scheme-valued point of `G` is an fppf covering
family of that point, and over it the base change of `b` becomes a base change of `a`.  Any
property of morphisms of algebraic spaces over `S` which is local on the base for the fppf
topology therefore passes from `a` to `b`.

Applied to separatedness and local quasi-finiteness this is the content of **Stacks 046J**,
whose conclusion is moreover that `b` is representable *by schemes*.  That half is effective
descent of schemes along the fppf covering the right-hand column provides: each base change of
`a` is a separated, locally quasi-finite algebraic space over a scheme, hence a scheme by
Stacks 03XX, and Stacks 02W8 descends the family to a scheme over the base.

## Main results

* `AlgebraicGeometry.Space.isRepresentableByAlgebraicSpaces_of_isPullback_of_descent`
  deduces representability of `b` by algebraic spaces from it.
* `AlgebraicGeometry.Space.isRepresentableByAlgebraicSpaces_of_comp_of_flat_surjective` is the
  source's deduction of Stacks 0AMP from the bootstrap theorem Stacks 04S6 part (3), which it
  takes as the input `AlgebraicGeometry.Space.IsBootstrapAlgebraicSpaceAlongFlatSurjection`.
  That input is proved as `AlgebraicGeometry.Space.isBootstrapAlgebraicSpaceAlongFlatSurjection`,
  and Stacks 0AMP itself, with nothing carried, is
  `Space.isRepresentableByAlgebraicSpaces_of_comp_of_flat_surjective_unconditional`
  in `StacksFrontier/AlgebraicGeometry/Spaces/Representable/Bootstrap/FinalBootstrap.lean`.

## Implementation notes

The hypotheses on `g` and on `a` are read through
`AlgebraicGeometry.Space.HasProperty`, which is the definition of Stacks 03YK: a morphism of
presheaves representable by algebraic spaces has a property of morphisms of algebraic spaces
when every base change of it along a scheme-valued point of its target has that property.
Surjectivity of `g` is therefore the surjectivity of each of those base changes, not
surjectivity of `g` as a map of presheaves; the two agree for a morphism representable by
algebraic spaces, but the former is what Stacks 03YK says and what the covering condition of
Stacks 03Y8 consumes verbatim.

Representability of `b` is obtained the way the source obtains it, by effective descent of
schemes along the one-member fppf covering `{F → G}`, and so needs no bootstrap theorem.  The
descent input is `isEffectiveDescentAlongSurjectiveFlat_isSeparated_inf_locallyQuasiFinite_inf_lft`
in this namespace, Stacks 02W8 at its own property along a single surjective flat chart of the
site, which this library proves unconditionally; the reduction to a single chart is the scheme
atlas of the algebraic space `h_{a₀} ×_G F`, exactly the source's `U → F`.

The two locality inputs are both available.  Separatedness is fppf local on the base by Stacks
0421, `AlgebraicGeometry.Space.separated_isLocalAtTarget_fpqc` read at the fppf precoverage
through `AlgebraicGeometry.fppfPrecoverage_le_fpqcPrecoverage`, and local quasi-finiteness by
Stacks 0427, `AlgebraicGeometry.Space.isLocallyQuasiFinite_isLocalAtTarget_fppf`.  So Stacks
046J is proved here with exactly the hypotheses of the source.

Stacks 0AMP is a different matter.  Its source proof is an appeal to the bootstrap theorem
Stacks 04S6 part (3), and it is equivalent to that condition rather than weaker than it: read
over the terminal object of the site, "`b` is representable by algebraic spaces" for the
structure morphism of a sheaf says that the sheaf is an algebraic space.  This file therefore
proves Stacks 0AMP from the bootstrap theorem, taken as an input; the bootstrap theorem is
proved in `StacksFrontier/AlgebraicGeometry/Spaces/Representable/Bootstrap/Unconditional.lean`, and
the
two are put together in
`StacksFrontier/AlgebraicGeometry/Spaces/Representable/Bootstrap/FinalBootstrap.lean`.

Local quasi-finiteness needs no hypothesis at all: Stacks 0427 is available at the fppf
precoverage as `AlgebraicGeometry.Space.isLocallyQuasiFinite_isLocalAtTarget_fppf`, so
`AlgebraicGeometry.Space.hasProperty_of_isPullback_of_fppfCover` specialised to local
quasi-finiteness is unconditional.

The witness of representability of `b` appears in the type of
`AlgebraicGeometry.Space.HasProperty`, so the final statement quantifies over it
existentially rather than naming one; the objects of
`AlgebraicGeometry.Space.AlgebraicSpaces` carry their algebraicity in a `Prop` field, so the
proposition does not in fact depend on which witness is chosen.

## References

* [Stacks Project, Tag 046J](https://stacks.math.columbia.edu/tag/046J)
* [Stacks Project, Tag 03XX](https://stacks.math.columbia.edu/tag/03XX)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
* [Stacks Project, Tag 0427](https://stacks.math.columbia.edu/tag/0427)
* [Stacks Project, Tag 0AMP](https://stacks.math.columbia.edu/tag/0AMP)
* [Stacks Project, Tag 0421](https://stacks.math.columbia.edu/tag/0421)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for `HasPullbacks` on presheaves over the big fppf site is expensive
/-- Pullbacks of presheaves on the big fppf site of `S` (instance search times out without
this shortcut). -/
instance hasPullbacks_presheaf_SeparatedQuasiFiniteDescent :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

/-- Shortcut for `HasLimit (cospan f g)` on presheaves on the big fppf site of `S`. -/
instance (priority := high) hasPullback_presheaf_SeparatedQuasiFiniteDescent
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

end AlgebraicGeometry.Space

end
