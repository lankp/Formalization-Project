/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/DeducingFullyFaithfulness/DerivedTensorResidueFieldSkyscraper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalSurjectivity
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeLocallySurjective
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.StalkRingComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkPseudoCoherent
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.FibreCohomologyVanishing
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import Preliminaries.SheavesOfModules.Skyscraper

/-!
# Vanishing of a perfect complex near a point from its derived tensor product with a skyscraper

Let `X` be a Noetherian scheme, `x` a point of `X`, `𝒪_x` the skyscraper sheaf at `x` with value
the residue field `κ(x)` of the local ring `𝒪_{X,x}`, and `K` a perfect object of `D(𝒪_X)`. If
the derived tensor product `K ⊗^𝐋_{𝒪_X} 𝒪_x` has no cohomology at `x` in degree `i`, then the
degree-`i` cohomology of `K` vanishes on an open neighbourhood of `x`; if it has no cohomology at
`x` at all, then `K` vanishes on an open neighbourhood of `x`.

## Main definitions

* `AlgebraicGeometry.residueFieldStalkModule`: the residue field at `x` as a module over the
  stalk of the sheaf of rings at `x`.

## Main results

The forms with `H^i(X, K ⊗^𝐋_{𝒪_X} 𝒪_x)` in place of the derived stalk are in
`LocalVanishingCriteria` of
`StacksFrontier.AlgebraicGeometry.DerivedVarieties.DeducingFullyFaithfulness`.

## Implementation notes

The hypothesis is read on the derived stalk at `x`: the derived tensor product with a skyscraper at
`x` has its cohomology concentrated at `x`, and there global cohomology is the stalk.

Taking the derived stalk at `x` turns `⊗^𝐋_{𝒪_X}` into `⊗^𝐋_{𝒪_{X,x}}`, by the derived form of
[Stacks, Tag 01CB], and turns the skyscraper at `x` into its value, so the hypothesis becomes the
vanishing of `H^i(K_x ⊗^𝐋_{𝒪_{X,x}} κ(x))`. The derived stalk `K_x` is pseudo-coherent because `K`
is perfect, hence bounded with coherent cohomology by [Stacks, Tag 0FXU], and over a Noetherian
ring that is pseudo-coherence by [Stacks, Tag 066E]. So [Stacks, Tag 068U] applies at the maximal
ideal of `𝒪_{X,x}`: the element it produces outside the maximal ideal is a unit, and `H^i(K_x)`
vanishes. Finally the degree-`i` cohomology sheaf of `K` is coherent, so a vanishing stalk at `x`
forces vanishing stalks on a neighbourhood of `x`, by [Stacks, Tag 01Y3]; for part (6) just the
finitely many degrees inside the cohomological bounds of `K` need a neighbourhood, and their
intersection is still open.

The stalk of the sheaf of rings is taken in `RingCat`, which is where the derived tensor product of
sheaves of modules puts the scalars of a stalk. Its commutativity, locality and Noetherianness come
from `DCAG.StalkRingComparison`. The residue field is written as `κ(𝔪)` for the maximal
ideal of that ring, built through `AlgebraicGeometry.residueFieldModuleCat` because instance
synthesis cannot assemble the module structure at the stalk ring in place.

## References

* [Stacks Project, Tag 0G03](https://stacks.math.columbia.edu/tag/0G03)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 01Y3](https://stacks.math.columbia.edu/tag/01Y3)
* [Stacks Project, Tag 066E](https://stacks.math.columbia.edu/tag/066E)
* [Stacks Project, Tag 068U](https://stacks.math.columbia.edu/tag/068U)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FXU](https://stacks.math.columbia.edu/tag/0FXU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace DCAG.Perfect

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.AssociatedSheaf.hasModuleSheafify
  DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective

namespace AlgebraicGeometry

/-- The residue field `κ(p)` of a prime ideal, as a module over the ring. -/
public def residueFieldModuleCat {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    ModuleCat.{u} R :=
  ModuleCat.of R p.ResidueField

/-- The residue field `κ(x) = 𝒪_{X,x}/𝔪_x` at a point of a scheme, as a module over the stalk at
`x` of the sheaf of rings, which is the ring over which the derived stalk of a sheaf of modules is
a module. -/
public def residueFieldStalkModule (X : Scheme.{u}) (x : X) :
    ModuleCat.{u} (ToType (DCAG.StalkRingComparison.stalkRing X x)) :=
  residueFieldModuleCat
    (IsLocalRing.maximalIdeal (ToType (DCAG.StalkRingComparison.stalkRing X x)))

/-- The skyscraper sheaf `𝒪_x` of `𝒪_X`-modules at `x` with value the residue field `κ(x)`. -/
public def residueFieldSkyscraperSheaf (X : Scheme.{u}) (x : X) :
    SheafOfModules.{u} X.ringCatSheaf :=
  SheafOfModules.skyscraperObj X.ringCatSheaf x (residueFieldStalkModule X x)

end AlgebraicGeometry

end
