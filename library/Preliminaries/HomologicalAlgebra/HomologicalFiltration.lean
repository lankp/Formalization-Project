/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/SpectralSequence/HomologicalFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.InducedFiltration
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.PageComplex
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.StablePage
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Basic.Convergence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Cycles
public import Preliminaries.Tags.StacksAttribute

@[expose] public section

/-!
# Filtered complexes in homological indexing and their spectral sequences

A cochain complex `X` of modules whose degree `-n` is thought of as chain degree `n`, together
with an increasing filtration of each term by submodules compatible with the differential, has a
spectral sequence in homological indexing. This file sets up that filtration, the data
identifying an abstract spectral sequence with the pages of such a filtration, the convergence
predicate, and the construction of that data from the subobject calculus of a decreasing
filtration by subobjects.

## Main definitions

* `CochainComplex.Tor.HomologicalFiltration` is an increasing degreewise filtration by
  submodules, compatible with the differential, indexed so that `step p n` sits in chain
  degree `n`.
* `CochainComplex.Tor.HomologicalFiltration.pageCycles` and `pageRelations` are the numerator
  and the denominator presenting the `r`-th page.

## Implementation notes

Two shapes of spectral sequence occur, with `r`-th differential of bidegree `(r - 1, -r)` and
`(-r, r - 1)`; a `Bool` selects which of the two coordinates of a double complex is used as the
filtration degree, and `filtrationBidegree` places the pair `(p, n)` of filtration and total
degree in the corresponding bidegree. Pages are presented by surjections from the cycle
representatives whose kernels are exactly the standard page relations, and both the
differentials and the page-turning isomorphisms are required to act on representatives as in the
filtered-complex construction; pagewise abstract isomorphisms do not suffice. Convergence uses
the filtration induced on homology and the unique comparison compatible with cycle classes.

Passing from a decreasing filtration by subobjects to an increasing filtration by submodules
negates both the filtration index and the degree, and turns the cohomological spectral sequence
of the subobject calculus into a homologically indexed one by reindexing along an embedding of
complex shapes.

## References

* [The Stacks Project, Tag 012M](https://stacks.math.columbia.edu/tag/012M)
* [The Stacks Project, Tag 012X](https://stacks.math.columbia.edu/tag/012X)
-/

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.Tor

universe u v w

/-- The submodule underlying the image subobject of a map of modules is its range. -/
theorem subobjectModule_imageSubobject
    {R : Type u} [Ring R] {X Y : ModuleCat.{v} R} (f : X ⟶ Y) :
    ModuleCat.subobjectModule Y (imageSubobject f) = LinearMap.range f.hom := by
  change LinearMap.range (imageSubobject f).arrow.hom = _
  conv_rhs => rw [← imageSubobject_arrow_comp f]
  rw [ModuleCat.hom_comp,
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr
        ((ModuleCat.epi_iff_surjective (factorThruImageSubobject f)).mp inferInstance))]

end CochainComplex.Tor

end
