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

If `K_x` is a module `M` in degree `0`, then the stalk of `H^0(K)` at `x` is `M`.

## Main results

* `AlgebraicGeometry.derivedStalkCompHomologyIso`: the natural isomorphism
  `(−)_x ∘ H^n ≅ H^n ∘ (−)_x` between the stalk of a cohomology sheaf and the cohomology of the
  derived stalk.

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
