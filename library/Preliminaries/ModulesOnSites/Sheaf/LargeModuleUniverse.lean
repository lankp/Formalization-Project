/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LargeModuleUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Sheaves.Sheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sheaves of modules on a topological space in a module universe above the space's

Mathlib makes `SheafOfModules.{v} R`, for `R` a sheaf of `RingCat.{u}`-valued rings on a space
in `Type u`, abelian under two hypotheses on the site — `HasSheafify` and
`WEqualsLocallyBijective` for `AddCommGrpCat.{v}` — and supplies those hypotheses only at
`v = u`. It makes the category Grothendieck abelian, hence gives it enough injectives and so
right derived functors, only at `v = u` as well
(`SheafOfModules.instIsGrothendieckAbelian`, stated for `C : Type u` small and
`R : Sheaf J RingCat.{u}`).

A sheaf of modules whose module universe exceeds the universe of the space therefore has, in
Mathlib as it stands, no abelian structure and no cohomology. That is the obstruction met by the
higher-degree comparison of Stacks 0DWR, whose statement places a sheaf of modules on
`Spec A \ V(I)` in a module universe `v` independent of the universe `u` of the ring: the
`p`-th right derived functor of its sections cannot be written down at all.

This file removes the first half of that obstruction and locates the second half exactly.

## Main results

* `DCAG.LargeModuleUniverse.hasSheafify` and
  `DCAG.LargeModuleUniverse.wEqualsLocallyBijective` — the two hypotheses of Mathlib's
  abelian structure, for abelian groups in a universe above the universe of the space. These
  are instances, so with them in scope **sheaves of modules on a space in `Type u` with module
  universe `max u v` form an abelian category**: Mathlib's abelian structure applies, and needs
  no proof beyond instance search.
* `DCAG.LargeModuleUniverse.hasFilteredColimitsOfSize` and
  `DCAG.LargeModuleUniverse.ab5OfSize`, with Mathlib's instance
  `CategoryTheory.locallySmall_self` (the morphisms already live in `max u v`) — three of the
  four fields of `CategoryTheory.IsGrothendieckAbelian.{max u v}` for that category.

## The remaining gap, and what is built here towards it

A separator for `SheafOfModules.{max u v} R` would follow, as it does at `v = u`, from one for
`PresheafOfModules.{max u v} R.obj` along the sheafification adjunction
(`CategoryTheory.HasSeparator.of_adjunction`). Mathlib's separator for presheaves of modules is
the coproduct of the free modules on the representable presheaves, and the free module functor
it uses, `PresheafOfModules.free`, has signature
`(Cᵒᵖ ⥤ Type u) ⥤ PresheafOfModules.{u} R` for `R : Cᵒᵖ ⥤ RingCat.{u}`: the module universe is
tied to the *ring* universe, so neither the functor nor the separating family exists for a
module universe above it.

What is built here is that free module functor at an unrestricted module universe:

* `DCAG.LargeModuleUniverse.freeLarge` — the free `R`-module on a type whose universe may
  exceed that of `R`, with `DCAG.LargeModuleUniverse.freeLargeMk`,
  `DCAG.LargeModuleUniverse.freeLargeDesc` and the extensionality lemma for it.
* `DCAG.LargeModuleUniverse.freeLargeObj` — the presheaf of modules sending `X` to the free
  `R.obj X`-module on `F.obj X`, for a presheaf of types `F` in a universe above that of `R`.

What is *not* built is the identification of
`freeLargeObj (uliftYoneda.obj X) ⟶ M` with `M.obj (op X)` and the separating property of that
family. Mathlib proves the corresponding statements at `v = u` under
`set_option backward.isDefEq.respectTransparency.types false`, which this development does not
use: the carrier of `(ModuleCat.restrictScalars φ).obj N` is `N` only up to unfolding
`restrictScalars`, so the restriction maps of a free presheaf of modules are type-correct only
at default transparency and `rw`/`simp` cannot see through them.
`DCAG.LargeModuleUniverse.freeLargeDescRestrict` is the device used here to avoid that option
in `freeLargeObj`: it absorbs the identification into a single definition, whose `apply` lemma
is then usable by `rw`. The same device will serve for the separating family.

## References

* [Stacks Project, Tag 0DWR](https://stacks.math.columbia.edu/tag/0DWR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe w v u v₁ u₁

namespace DCAG.LargeModuleUniverse

/-! ### Abelian structure -/

/-- Abelian groups in a universe above the universe of a space may be sheafified over that
space. Mathlib's sheafification of concrete-category-valued presheaves asks the forgetful
functor to preserve colimits over the covers of the site; those are indexed in the universe of
the space, and the forgetful functor of abelian groups preserves filtered colimits of its own
(larger) size, which is enough once the size is shrunk. -/
instance hasSheafify (Y : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{max u v} := by
  have : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{max u v}) :=
    preservesFilteredColimitsOfSize_shrink.{u, v, u, v} _
  infer_instance

/-- For abelian groups in a universe above the universe of a space, becoming an isomorphism
after sheafification over that space is being locally bijective. Mathlib's instance for a
concrete category asks the category's carrier universe to be exactly the universe of the site,
so it is applied here to a small model of the site in the larger universe and transported back
along the equivalence. -/
instance wEqualsLocallyBijective (Y : TopCat.{u}) :
    (Opens.grothendieckTopology Y).WEqualsLocallyBijective AddCommGrpCat.{max u v} := by
  have hsm : EssentiallySmall.{max u v} (Opens Y) := inferInstance
  have h : ((equivSmallModel.{max u v} (Opens Y)).inverse.inducedTopology
      (Opens.grothendieckTopology Y)).WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
    inferInstance
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

/-! ### Three of the four Grothendieck axioms

**Sheaves of modules on a space in `Type u` form an abelian category in every module universe
above `u`**: with the two instances above in scope, Mathlib's abelian structure for sheaves of
modules has its hypotheses, so `Abelian (SheafOfModules.{max u v} R)` is found by instance
search. No declaration here asserts that separately — an `Abelian` structure is not a
proposition, and a second instance for it would give two paths to the same structure. The
statement of `DCAG.LargeModuleUniverse.isGrothendieckAbelian_of_hasSeparator` below carries
the instance as an argument of `CategoryTheory.IsGrothendieckAbelian`, and so witnesses it. -/

end DCAG.LargeModuleUniverse

end
