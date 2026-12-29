/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/SheafSectionsRightDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
public import Preliminaries.Tags.StacksAttribute

open DCAG.Injectives.KInjectiveResolution

/-!
# Derived sections of unbounded complexes of sheaves of modules

Specialisation of
  `hasPointwiseRightDerivedFunctor_mapHomologicalComplex_comp_Q`
to the functor of sections of a sheaf of modules over a ringed site: the degreewise sections
of an unbounded complex of modules, followed by the localization to the derived category of
abelian groups, have a right derived functor on the whole unbounded derived category.

## Main results

* `CategoryTheory.Sheaf.additive_sheafSections_obj`: evaluating a sheaf at an object of the
  site is an additive functor.  Mathlib has this for presheaves
  (`CategoryTheory.evaluation`) but not through `sheafSections`, and it is what makes the
  sections functor of a sheaf of modules additive.

## Implementation notes

Mathlib's `IsGrothendieckAbelian.{u} (SheafOfModules.{u} R)` is stated for a site `C` with
`[SmallCategory C]`, a ring sheaf valued in `RingCat.{u}` and modules in universe `u`: a
single universe throughout.  The statements below therefore run in that one universe.  A
consumer whose site, hom, ring and module universes are independent (even with `UnivLE`
between them) does not meet that hypothesis; the narrowing to a common universe is
load-bearing, not cosmetic.

## References

* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 0F16](https://stacks.math.columbia.edu/tag/0F16)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  (A : Type*) [Category* A] [Preadditive A] [Limits.HasZeroMorphisms A]

/-- Evaluation of a sheaf at an object of the site is additive. -/
instance additive_sheafSections_obj (X : Cᵒᵖ) :
    ((sheafSections J A).obj X).Additive where
  map_add := rfl

end CategoryTheory.Sheaf
