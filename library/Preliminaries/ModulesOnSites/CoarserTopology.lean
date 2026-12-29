/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/CoarserTopology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.ModulesOnSites.RingedSite
import Preliminaries.Tags.StacksAttribute

/-!
# Sheaves of modules for a coarser topology

Let `C` be a category carrying two Grothendieck topologies `J' ≤ J`, and let `R` be a sheaf of
rings for `J`. Then `R` is also a sheaf of rings for `J'`, and the identity functor on `C` is a
morphism of sites `C_J ⟶ C_{J'}` whose direct image `ε_*` is the identity on underlying
presheaves and whose inverse image `ε^*` is `J`-sheafification. This file builds that pair for
sheaves of modules, proves it adjoint, and deduces that `ε_*` preserves K-injective complexes.

## Main definitions

* `AlgebraicGeometry.RingedSite.ofLe`: a ringed site, regarded as a ringed site for a coarser
  topology.

## Implementation notes

`ε_*` is *defined* to be the identity on underlying presheaves of modules, rather than obtained
from `SheafOfModules.pushforward` along the identity functor of `C`. Both are the direct image
of the same morphism of sites, but the latter inserts `Functor.op (𝟭 C)` and a restriction of
scalars along `𝟙 R` into every object, so that sections of `ε_* M` over `U` are no longer the
*same term* as sections of `M` over `U`. That identity of terms is what makes the comparison
maps of a complex over the two sites literally equal.

`ε^*` is exact. Left exactness is `PreservesFiniteLimits`, a composite of the forgetful functor
to presheaves of modules, which is a right adjoint, with `J`-sheafification, which is left exact.
Right exactness needs no separate argument: `ε^*` is a left adjoint.

Exhibiting the adjunction `ε^* ⊣ ε_*` is a restriction of Mathlib's
`PresheafOfModules.sheafificationAdjunction` along the fully faithful forgetful functor
`SheafOfModules.{v} (ringSheafOfLe h R) ⥤ PresheafOfModules.{v} R.obj`, by
`CategoryTheory.Adjunction.restrictFullyFaithful`. Both commutation isomorphisms it asks for are
the identity: `ε^*` is by definition the composite of that forgetful functor with
sheafification, and `ε_*` followed by the forgetful functor is the forgetful functor of the
finer site, since `ε_*` does not change the underlying presheaf of modules.

## References

* [Stacks Project, Tag 0F17](https://stacks.math.columbia.edu/tag/0F17)
* [Stacks Project, Tag 093Y](https://stacks.math.columbia.edu/tag/093Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w r

namespace AlgebraicGeometry.RingedSite

/-- A ringed site, regarded as a ringed site for a coarser topology: the structure sheaf for the
finer topology is a sheaf for the coarser one. -/
abbrev ofLe (S : RingedSite.{u, w, r}) {J' : GrothendieckTopology S.C} (h : J' ≤ S.J) :
    RingedSite.{u, w, r} where
  C := S.C
  J := J'
  O := ⟨S.O.obj, S.O.property.of_le h⟩

end AlgebraicGeometry.RingedSite

end
