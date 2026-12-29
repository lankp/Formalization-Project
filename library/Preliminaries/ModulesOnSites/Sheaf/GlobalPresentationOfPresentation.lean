/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GlobalPresentationOfPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.SitesAndSheaves.UniverseLiftColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure

/-!
# A global presentation from a presentation

`SheafOfModules.HasGlobalPresentation`, the global condition of Stacks 03DE(6) underlying
quasi-coherence on an arbitrary site, asks for a presentation of a sheaf of modules *after*
raising the universe of its sections to one containing the site, by
`SheafOfModules.uliftForPresentation`.  Mathlib's `SheafOfModules.Presentation` is a
presentation of the sheaf itself.  This file produces the first from the second.

The content is that the universe lift carries the two colimits a presentation consists of — a
coproduct of copies of the structure sheaf, and a cokernel — to colimits of the same shape.
That is not formal: a colimit of sheaves of modules is the sheafification of the colimit of the
underlying presheaves, and the lift is only defined objectwise, so it has to be shown to commute
with sheafification.  The module doc of
`Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels` lists the cokernel half as one
of the three things that are "not formal consequences of the two presentations", and
`SheafOfModules.HasGlobalPresentation.of_isColimit_cokernelCofork_of_lift` takes it as a
hypothesis; `SheafOfModules.uliftForPresentationFunctor_preservesColimits` discharges it.

## Main definitions

* `SheafOfModules.uliftForPresentationFunctor` bundles `SheafOfModules.uliftForPresentation`
  and `SheafOfModules.uliftForPresentationMap` into a functor.

## Main results

* `SheafOfModules.uliftForPresentationFunctor_preservesColimits`: raising the universe of the
  sections of a sheaf of modules preserves colimits.

## Implementation notes

Colimit preservation is proved as in
`AlgebraicGeometry.SheafOfModules.toSheaf_preservesColimits`: the forgetful functor to abelian
sheaves reflects isomorphisms, hence reflects the colimits it preserves, and after composing
with it the universe lift of sheaves of modules *is* the universe lift of abelian sheaves, by
`Iso.refl`, which preserves colimits by
`DCAG.Sheaves.UniverseLift.sheafCompose_uliftFunctor_preservesColimits`.  The two
`CategoryTheory.Limits.preservesColimitsOfSize_of_univLE` steps shrink the diagram size from the
one at which the forgetful functors are known to preserve colimits — the module universe, with
the site universes adjoined for the morphisms — down to the module universe of the source, which
is where the diagrams of a presentation live; the universe arguments are written out because the
`max` equations they solve have no most general solution.

The index types of a global presentation lie in the presentation universe, so the index type of
a presentation is lifted with `ULift`; that is a reindexing of a coproduct along an equivalence
of index types and carries no further content.

Nothing here carries a Stacks attribute: these are the inputs for the quasi-coherence clauses of
Stacks 03DL and 03L6, not statements of them.

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r m t

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- **Raising the universe of the sections of a sheaf of modules preserves colimits.** -/
theorem uliftForPresentationFunctor_preservesColimits
    [HasWeakSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    [HasWeakSheafify J AddCommGrpCat.{max t m}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max t m}] :
    PreservesColimitsOfSize.{m, m} (uliftForPresentationFunctor.{u, v, r, m, t} (R := R)) := by
  let F := uliftForPresentationFunctor.{u, v, r, m, t} (R := R)
  let G := SheafOfModules.toSheaf.{max t m} R
  have h1 : PreservesColimitsOfSize.{m, m} (SheafOfModules.toSheaf.{m} R) :=
    preservesColimitsOfSize_shrink _
  have h2 : PreservesColimitsOfSize.{m, m} G :=
    preservesColimitsOfSize_of_univLE.{max m u t, max m t, m, m, _, _, _, _} _
  have h3 : PreservesColimitsOfSize.{m, m}
      (sheafCompose J AddCommGrpCat.uliftFunctor.{t, m}) :=
    DCAG.Sheaves.UniverseLift.sheafCompose_uliftFunctor_preservesColimits
  have e : F ⋙ G ≅
      SheafOfModules.toSheaf.{m} R ⋙ sheafCompose J AddCommGrpCat.uliftFunctor.{t, m} :=
    Iso.refl _
  have := h1
  have := h2
  have := h3
  let : PreservesColimitsOfSize.{m, m} (F ⋙ G) := preservesColimits_of_natIso e.symm
  let : ReflectsColimitsOfSize.{m, m} G := reflectsColimits_of_reflectsIsomorphisms
  exact preservesColimits_of_reflects_of_preserves F G

end SheafOfModules

end
