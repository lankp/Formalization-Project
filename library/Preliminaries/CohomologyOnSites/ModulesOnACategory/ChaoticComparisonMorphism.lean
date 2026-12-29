/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/ChaoticComparisonMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BrownRepresentability
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.ChaoticModelTransport
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The comparison morphism between a topology and the chaotic topology, on modules

Let `C` be a category carrying a Grothendieck topology `τ = J`, let `τ'` be the chaotic topology
on `C`, and let `O` be a `τ`-sheaf of rings.  The identity functor of `C` is a morphism of ringed
sites `ε : (C_τ, O_τ) ⟶ (C_τ', O_τ')`.  Every presheaf is a `τ'`-sheaf, so a module on
`(C_τ', O_τ')` is the same thing as a presheaf of `O`-modules; under that dictionary the two
functors attached to `ε` are the forgetful functor `ε_*`, which reads a `τ`-sheaf of modules as a
presheaf of modules, and `τ`-sheafification `ε^*`.

This file constructs `ε_*`, `ε^*` and their adjunction, records the exactness of `ε^*` and the
identity `ε^* ∘ ε_* = id`, and then passes to the unbounded derived categories.  Since `ε^*` is
exact it descends directly to `Lε^*`; `ε_*` is only left exact, so it acquires a genuine total
right derived functor `Rε_*`, computed by K-injective resolutions.  The derived functors are
again adjoint, and the identity `ε^* ∘ Rε_* = id` survives, so `Rε_*` is fully faithful.

Finally, for a full subcategory of `D(O)` which is stable under isomorphism and on which the unit
`M ⟶ Rε_*(ε^*M)` is invertible, `ε^*` lands in the full subcategory of `D(C_τ, O_τ)` cut out by
`Rε_*K` lying in the given one, and `Rε_*` restricts to an equivalence between the two.

## Implementation notes

`ε_*` is `SheafOfModules.forget` followed by restriction of scalars along the identity of `O`, the
latter inserted so that `ε_*` is literally the right adjoint of sheafification and the adjunction
is Mathlib's `PresheafOfModules.sheafificationAdjunction`; no new construction is needed at the
level of modules.  That the counit of this adjunction is invertible is the statement that a sheaf
of modules is its own sheafification, and it is what makes `ε_*` fully faithful.

The derived functor `Rε_*` is the total right derived functor of `ε_*` along the localization
`DerivedCategory.Qh` of the homotopy category.  It exists because sheaves of modules form a
Grothendieck abelian category, so every cochain complex admits a K-injective resolution, and
`ε_*` is additive.  The derived adjunction is not formal: it needs `Rε_*` to stay a right derived
functor after post-composition with `Lε^*`, which again comes from K-injective resolutions, and
this is supplied by `DCAG.DerivedFunctor.derivedAdjunction`.

The identity `ε^* ∘ Rε_* = id` is obtained by comparing two right derived functors of one and the
same functor.  Post-composing the comparison map of `Rε_*` with `Lε^*` exhibits `Rε_* ⋙ Lε^*` as
a right derived functor of `ε_*` followed by `Lε^*`, and the counit isomorphism identifies that
composite with the localization functor itself, of which the identity functor is visibly a right
derived functor; uniqueness of right derived functors then gives the isomorphism.

The restriction statements are phrased for an arbitrary property `P` of objects of `D(O)` which
is stable under isomorphism, rather than for the subcategory `QC(O)` of tag 0GYV specifically, so
that they apply to `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.IsQC` for any choice of
base-change data, and to any other such subcategory.  The hypothesis that the unit is invertible
on `P` is an input here: establishing it for `QC(O)` is where the source's acyclicity assumption
on K-flat complexes enters, and that assumption is not formalized in this file.

The module universe is `max u v r w` for an arbitrary `w`, which is the universe in which
`PresheafOfModules` and `SheafOfModules` over the site are Grothendieck abelian and therefore the
one in which both derived categories exist with morphism types in the module universe; the
universes of the site, of its morphisms and of the section rings are independent.

## References

* [Stacks Project, Section 21.42](https://stacks.math.columbia.edu/tag/0EWK)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 0GZS](https://stacks.math.columbia.edu/tag/0GZS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.ModulesOnACategory.ChaoticComparison

universe w u v r

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{r})
  [HasSheafify J AddCommGrpCat.{max u v r w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v r w}]

/-! ### The two derived categories -/

/-- Sheaves of modules on a site form a Grothendieck abelian category, with the site, ring and
module universes independent. -/
@[sga "4 II 6.7"]
instance sheafOfModules_isGrothendieckAbelian :
    IsGrothendieckAbelian.{max u v r w} (SheafOfModules.{max u v r w} R) :=
  DCAG.SheafOfModules.sheafModulesGrothendieck.{u, v, r, w} J R

/-- The derived category of `τ`-sheaves of `O`-modules, in the small-Hom model: its morphism
types lie in the module universe. -/
instance sheafOfModules_hasDerivedCategory :
    HasDerivedCategory.{max u v r w} (SheafOfModules.{max u v r w} R) :=
  DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian _

end DCAG.ModulesOnACategory.ChaoticComparison

end
