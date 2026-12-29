/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FinitePresentationOnSiteFiniteCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentGrothendieck
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationExtensionOnSite

/-!
# Finite direct sums of modules of finite presentation on a site

Let `R` be a sheaf of rings on a site.  A finite direct sum of sheaves of `R`-modules of finite
presentation (Stacks 03DL (7), in the rendering `SheafOfModules.IsFinitePresentationOnSite`) is of
finite presentation.  A zero module is the cokernel of the zero map between two empty coproducts of
copies of the structure sheaf, and a direct sum of two modules is an extension of one by the other,
so the binary case is the closure under extensions of Stacks 01BY (4).

## Main results

* `SheafOfModules.IsFinitePresentationOnSite.biprod`: a binary direct sum of modules of finite
  presentation is of finite presentation.

The closure under finite coproducts, which needs the zero case
`SheafOfModules.IsFinitePresentationOnSite.of_isZero`, is in
`StacksFrontier.AlgebraicGeometry.Topologies.FinitePresentationOnSiteFiniteCoproductsClosure`.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- **A binary direct sum of sheaves of modules of finite presentation is of finite
presentation**: it is an extension of the second summand by the first (Stacks 01BY (4)). -/
theorem IsFinitePresentationOnSite.biprod [Balanced (SheafOfModules.{w} R)]
    [HasZeroObject (SheafOfModules.{w} R)] {M N : SheafOfModules.{w} R} [HasBinaryBiproduct M N]
    (hM : M.IsFinitePresentationOnSite) (hN : N.IsFinitePresentationOnSite) :
    (M ⊞ N).IsFinitePresentationOnSite :=
  DCAG.SheafOfModules.isFinitePresentationOnSite_X₂_of_shortExact
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact hM hN

end SheafOfModules
