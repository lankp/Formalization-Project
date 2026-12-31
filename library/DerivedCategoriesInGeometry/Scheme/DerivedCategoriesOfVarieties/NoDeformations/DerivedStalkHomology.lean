/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/NoDeformations/DerivedStalkHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# The stalk of a cohomology sheaf is the cohomology of the derived stalk

The stalk functor `DCAG.ModuleSkyscraper.modulesStalkFunctor X x` is exact, and
`AlgebraicGeometry.derivedStalkFunctor x` is the functor it induces on unbounded derived
categories. An exact functor commutes with the homology of the derived category
(`DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso`), so the stalk at `x` of the `n`-th
cohomology sheaf of `K` is the `n`-th cohomology of the derived stalk `K_x`.

The consequence this is wanted for: when `K_x` is a single module `M` in degree `0` — the shape
the Koszul description of [Stacks, Tag 0G0N] produces — the stalk of `H^0(K)` at `x` is `M`, and
in particular its annihilator is the annihilator of `M`.

## Main results

* `AlgebraicGeometry.derivedStalkCompHomologyIso`: the natural isomorphism
  `(−)_x ∘ H^n ≅ H^n ∘ (−)_x` between the stalk of a cohomology sheaf and the cohomology of the
  derived stalk.

## Implementation notes

`DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso` was stated for exact functors between
module categories; the proof uses nothing of the module structure, so it is stated for exact
functors between abelian categories and applied here to the stalk functor, whose target is a
module category but whose source is a category of sheaves of modules.

`DerivedCategory.singleFunctorCompHomologyFunctorIso` identifies the `n`-th cohomology of an
object concentrated in degree `n` with that object.

## References

* [Stacks Project, Tag 0G0N](https://stacks.math.columbia.edu/tag/0G0N)
* [Stacks Project, Tag 0G0R](https://stacks.math.columbia.edu/tag/0G0R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u w

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (x : X) [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w} (ModuleCat.{u} (X.presheaf.stalk x))]

/-- **The stalk of a cohomology sheaf is the cohomology of the derived stalk.** -/
def derivedStalkCompHomologyIso (n : ℤ) :
    derivedStalkFunctor x ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) n ≅
      DerivedCategory.homologyFunctor X.Modules n ⋙
        DCAG.ModuleSkyscraper.modulesStalkFunctor X x :=
  DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso
    (DCAG.ModuleSkyscraper.modulesStalkFunctor X x) n

end AlgebraicGeometry

end
