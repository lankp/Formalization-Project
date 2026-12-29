/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleBaseChangeChartUnitTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit
public import Preliminaries.Categories.Adjunction.UnitSectionProjection

/-!
# The chart projection of the unit of étale restriction, and the comparison of direct images

Let `f : X ⟶ Y` be an étale *representable* morphism of algebraic spaces over a scheme `S` in a
big fppf site `B`.
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleBaseChangeChartUnit.lean`
reduces **(†)** — the statement that the adjoint-canonical comparison
`AlgebraicGeometry.Space.smallBaseChangeModulePushforwardIso` of the two direct images of modules
agrees with the hand-built `AlgebraicGeometry.Space.modulePushforwardChartIso` — to a single
equation of units, and proves every ingredient of that equation.  This file carries out the
assembly and proves (†).

## Implementation notes

**Where the sections are read.**  Every step is taken with the *set-level* chart projection
`AlgebraicGeometry.Space.chartSetProj`, applied to the sheaf of sets underlying the module in
question, and never with the module-level `AlgebraicGeometry.Space.chartModProj`.  That is
forced.  The module-level projection has the sections of
`AlgebraicGeometry.Space.modulePushforward` as its domain, so feeding it a section of the
*other* spelling of the direct image — the one
`DCAG.Sheaves.RingedToposModules.pushforwardModules` of the morphism of ringed topoi, which is
where the unit of Stacks 03D7 lives — makes the elaborator compare two presheaves *of modules*
whose sections at the pullback of a module are a sheafified tensor product, and the heartbeat
budget is gone at `whnf`.  The set-level projection has a sheaf of sets as its domain, and both
module spellings reduce to one and the same sheaf of sets; each of the two conversions is then
affordable.  With `chartModProj` the transport below does not elaborate, with
`chartSetProj` it does.

**The imported sectionwise identity is used directly, not restated.**
`AlgebraicGeometry.Space.modulePullbackAdjunction_unit_val_app` of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModulePullbackSpellingBridge.lean`
is applied as it stands
at the one place that uses it, `.chartSetProj_modulePullbackAdjunction_unit`.  The two spellings of
the sheaf of rings over which the sections are taken (`AlgebraicGeometry.Space.Modules`' own, and
`DCAG.Sheaves.RingedToposModules.structureRingSheaf` of the small étale ringed topos) are
reconciled at elaboration, but the imported statement matches on the nose here, so a local
restatement would only be a second declaration of one statement.  The set-level projection above
is a different matter: without it the transport does not elaborate.

**One declaration per step.**  As in
`PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleBaseChangeChartUnit.lean`, the heartbeat budget
is per declaration and several of these steps cost a large fraction of one, so each is its own
declaration and the chain is assembled from them.

No `@[stacks]` attribute is carried by the sectionwise steps: they are readings on sections of
comparisons that already carry their tags.  (†) itself is an identification of two comparisons,
not an assertion of a numbered result.

## References

* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.RingedToposModules

universe u

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (hrep : yoneda.relativelyRepresentable f.hom)

/-! ### The imported sectionwise identity of the direct images, restated -/

/-- **The hand-built comparison of the two direct images of modules is the chart projection on
sections**, restated with the projection written as
`AlgebraicGeometry.Space.chartSetProj`.  This is
`AlgebraicGeometry.Space.modulePushforwardChartIso_hom_app_val_app`. -/
theorem modulePushforwardChartIso_hom_app_chartSetProj
    (N : Modules.{u, u} B S hS X.1 X.2) (V : SmallEtale B S hS Y.1)
    (n : ((modulePushforward B S hS f).obj N).val.obj (op V)) :
    ((modulePushforwardChartIso B S hS f hrep).hom.app N).val.app (op V) n =
      chartSetProj B S hS f hrep (moduleSetSheaf B S hS X N) V n :=
  modulePushforwardChartIso_hom_app_val_app B S hS f hrep N V n

/-! ### The transport of the unit under the chart projection -/

/-- **The transport.**  The chart projection of the unit of Stacks 03D7 does not see which of
the two spellings of the direct image of modules the unit is taken in: the comparison of the two
is the identity on underlying sheaves of sets, and the chart projection factors through them.

This is the step the implementation notes of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleBaseChangeChartUnit.lean`
record as the one that
does not elaborate.  It is `DCAG.CategoryTheory.proj_congr` — an arbitrary projection applied
to an equality of sections, with the equality first — at the chart projection; the set-level
projection is what makes it elaborate, see the implementation notes. -/
theorem chartSetProj_modulePullbackAdjunction_unit (M : Modules.{u, u} B S hS Y.1 Y.2)
    (V : SmallEtale B S hS Y.1) (x : M.val.obj (op V)) :
    chartSetProj B S hS f hrep
        (moduleSetSheaf B S hS X ((modulePullback B S hS f).obj M)) V
        (((modulePullbackAdjunction B S hS f).unit.app M).val.app (op V) x) =
      chartSetProj B S hS f hrep
        (moduleSetSheaf B S hS X ((modulePullback B S hS f).obj M)) V
        (((pullbackAdjPushforwardModules
          (smallEtaleRingedToposModulesHom B S hS f)).unit.app M).val.app (op V) x) := by
  have h := DCAG.CategoryTheory.proj_congr
    (modulePullbackAdjunction_unit_val_app B S hS f M (op V) x)
    (chartSetProj B S hS f hrep
      (moduleSetSheaf B S hS X ((modulePullback B S hS f).obj M)) V)
  exact h

end AlgebraicGeometry.Space

end
