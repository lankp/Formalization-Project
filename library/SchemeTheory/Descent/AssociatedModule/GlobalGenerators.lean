/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/GlobalGenerators.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.FullyFaithful
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import SchemeTheory.Descent.AssociatedModule.EssentialImage
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.Stacks.Quasicoherent.Descent.AssociatedModuleColimits
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Logic.Small.Basic
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation

/-!
# A global presentation on a site with a final object is a presentation

A global presentation in the sense of Stacks 03DE (6) — `SheafOfModules.HasGlobalPresentation` —
indexes its two coproducts by types in `Type (max u v r)`, where `u` and `v` are the universes of
the objects and the morphisms of the site and `r` that of the sections.  Mathlib's
`SheafOfModules.free` is indexed by `Type r`, so on a *big* site, where `u = r + 1`, the two
notions are not interchangeable by shrinking the index types: on a big site they cannot be
shrunk at all, since `UnivLE.{r + 1, r}` is false by `not_univLE_succ`.

What makes them interchangeable all the same is that on a site with a final object the global
sections of a sheaf of modules form a `Type r`-small type — a section is determined by its value
at the final object — which is the hypothesis of
`SheafOfModules.HasGlobalPresentation.nonempty_presentation_of_small_sections`.  This file
supplies it, and so gets a `SheafOfModules.Presentation` out of a global presentation with no size
hypothesis on the site.

The *generators* half of that is also recorded on its own, under the hypothesis of smallness of
the sections of the one module.  Writing `L` for the universe lift
`SheafOfModules.uliftForPresentation`, the presentation gives an epimorphism `b : P ⟶ L M` out of
a coproduct of copies of `L (unit R)`, so each of its components is a global section of `L M`,
hence — the lift being full — the lift of a global section of `M`.  Those sections all occur in a
`Type r`-indexed enumeration of *all* global sections of `M`, so `b` factors through the lift of
the canonical map `free I₀ ⟶ M` out of the free module on that enumeration; and the lift being
faithful, and therefore reflecting epimorphisms, that canonical map is itself an epimorphism.

## Main results

* `SheafOfModules.small_sections_of_isTerminal`: on a site with a final object the global
  sections of a sheaf of modules are `Type r`-small.

## Implementation notes

`SheafOfModules.small_sections_of_isTerminal` is what makes the shrinking possible, and it
applies on the big fppf site of `S` and on every localization of it: the site itself has the
final object `AlgebraicGeometry.BigFppfOver.isTerminalOpensObjTop`, and a slice has the final
object `CategoryTheory.Over.mkIdTerminal`.  It is the reason the shrinking goes through here
where shrinking the index types does not.

The *relations* half of a presentation — generating sections of `kernel σ.π` — does not need
exactness of the universe lift.  Only the kernel of the
lifted map is ever formed, inside
`SheafOfModules.HasGlobalPresentation.nonempty_presentation_of_small_sections`, and the global
sections of `kernel σ.π` are small for the same reason the sections of the module are, a final
object being a property of the site and not of the module.

## References

* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 01B4](https://stacks.math.columbia.edu/tag/01B4)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe r v u

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- **On a site with a final object the global sections of a sheaf of modules are small.**  A
global section is a compatible family of local sections, and compatibility along the unique
morphism to the final object determines every member of the family from the member at the final
object; so the global sections inject into the sections over the final object, which form a type
in `Type r`. -/
public theorem small_sections_of_isTerminal {T : C} (hT : IsTerminal T)
    (M : SheafOfModules.{r} R) : Small.{r} M.sections := by
  refine small_of_injective (f := fun s : M.sections ↦ s.val (op T)) ?_
  intro s t hst
  refine Subtype.ext (funext fun X ↦ ?_)
  rw [← s.property (f := (hT.from X.unop).op), ← t.property (f := (hT.from X.unop).op)]
  exact congrArg _ hst

end SheafOfModules

end
