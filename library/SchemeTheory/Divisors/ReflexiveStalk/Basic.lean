/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ReflexiveStalk/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.ReflexiveHull.DualStalk

/-!
# Reflexivity is reflexivity of the stalks

Let `X` be a scheme and let `F` be an `𝒪_X`-module such that `F` and its dual `F^∨` are of
finite presentation.  At a point `x`, Tag 01CP identifies the stalk of `F^∨` with the
`𝒪_{X,x}`-dual of `M = F_x` and the stalk of `F^∨∨` with its double dual, and under those two
identifications the stalk of the canonical map `F ⟶ F^∨∨` **is** the algebraic evaluation map
`M ⟶ M^**`.  Consequently `F` is reflexive if and only if every stalk of `F` is a reflexive
module over the local ring at that point.  That is the equivalence of the first two conditions
of [Stacks, Tag 0AY3](https://stacks.math.columbia.edu/tag/0AY3).

## Main results

* `dualStalkEquiv_germAt`: the germ formula for `dualStalkEquiv`, namely that it sends the germ
  of a local functional and the germ of a local section to the germ of the value.

## Implementation notes

The compatibility square is the one piece of Tag 0AY3 that the library did not already have:
`DCAG.AlgebraicGeometry.ReflexiveModules.dualStalkEquiv` is used elsewhere only through a
counting argument, and
`DCAG.AlgebraicGeometry.ReflexiveModules.modStalkEquivDualOfIsReflexive`
deliberately avoids the square by exhibiting the stalk as *some* dual rather than as its own
double dual.  It is proved here by a germ chase: both sides of the square are computed on germs
over a common open neighbourhood, where `dualStalkEquiv_germAt` turns each into a germ of a
value, and the two values agree by `toDoubleDual_val_app_apply`, which is the defining formula
for the canonical map.

`dualSheafHom_sectionsEquiv_app` records the small compatibility behind the `germ_apply` field
of Tag 01CP at the dual: a section of `F^∨` *is* a morphism of the restricted modules, and
`SheafHom.sectionsEquiv` recovers it unchanged.

The hypotheses are finite presentation of `F` and of `F^∨`, which is what Tag 01CP needs at the
two places it is applied; neither coherence nor local Noetherianity nor integrality is used
here.  `DCAG.AlgebraicGeometry.ReflexiveModules.isReflexive_tfae` supplies them from
coherence on a locally Noetherian scheme and adds the third condition of the tag.

## References

* [Stacks Project, Tag 01CP](https://stacks.math.columbia.edu/tag/01CP)
* [Stacks Project, Tag 0AVU](https://stacks.math.columbia.edu/tag/0AVU)
* [Stacks Project, Tag 0AY3](https://stacks.math.columbia.edu/tag/0AY3)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

open DCAG.SheafOfModules.SheafHomStalk

variable {X : Scheme.{u}}

/-! ### The germ formula for the stalk of a dual -/

/-- **The germ formula for `dualStalkEquiv`.**  The identification of the stalk of `F^∨` with
the dual of the stalk of `F` sends the germ of a local functional, evaluated at the germ of a
local section, to the germ of the value `DCAG.AlgebraicGeometry.ReflexiveModules.evalAt` of
the functional at the section. -/
public theorem dualStalkEquiv_germAt (F : X.Modules) [F.IsFinitePresentation] (x : X)
    (U : X.Opens) (hxU : x ∈ U) (s : Γ(dualSheaf F, U)) (m : Γ(F, U)) :
    dualStalkEquiv F x (germAt (dualSheaf F) U x hxU s) (germAt F U x hxU m)
      = ringGermAt X U x hxU (evalAt F s m) :=
  dualStalkEquiv_germ F x U hxU s m

end DCAG.AlgebraicGeometry.ReflexiveModules

end
