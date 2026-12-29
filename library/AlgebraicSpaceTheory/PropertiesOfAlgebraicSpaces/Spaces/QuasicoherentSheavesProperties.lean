/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentSheavesProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleSliceComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCoherator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDirectSums
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentTensorProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAssociatedModuleEssSurjFromChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import Preliminaries.ModulesOnSites.Topologies.GlobalPresentationComparison
public import Preliminaries.CohomologyOnSites.InternalHom.EssentiallySmallInternalHom
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomRestriction
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The category of quasi-coherent modules on an algebraic space

Let `S` be a scheme and `X` an algebraic space over `S`.  Stacks 03M1 lists six properties of
the category `QCoh(𝒪_X)` of quasi-coherent modules on the small étale ringed site of `X`, inside
the category `Mod(𝒪_X)` of all `𝒪_X`-modules: it is closed under direct sums, under colimits,
under kernels and cokernels, under the two-out-of-three property for short exact sequences, under
tensor products, and under the internal Hom out of a module of finite presentation.  This file
states and proves each of the six, one theorem per clause, for the `𝒪_X`-modules whose sections
lie in the universe of the schemes.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_kernel_and_cokernel`: **03M1 (3)**, kernels and
  cokernels.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_shortExact_twoOutOfThree`: **03M1 (4)**, two out
  of three for a short exact sequence of `𝒪_X`-modules.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_tensorModule_schemeUniverse`: **03M1 (5)**,
  tensor products.

## Implementation notes

`QCoh(𝒪_X)` is `AlgebraicGeometry.Space.QuasicoherentSheaves` (Stacks 03G9): the
`𝒪_X`-modules on the small étale ringed site `AlgebraicGeometry.Space.smallEtaleRingedSite`
which are quasi-coherent in the sense of Stacks 03DL(6), `SheafOfModules.IsQuasicoherentOnSite`.
The module universe is the universe `u` of the schemes, the one in which `Mod(𝒪_X)` is abelian
with no further input (the sheafification instances of
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian`).

Clauses (1) to (4) assemble results of this development: Descent, Proposition 03DX(2) on the
small étale site of `X`
(`AlgebraicGeometry.Space.isQuasicoherentOnSite_iff_isCartesianOnAffineCharts`), the cokernel
and kernel clauses, and Descent, Proposition 03DW in the uniform form
`AlgebraicGeometry.Space.surjective_val_app_of_epi_of_kernel_isCartesian`, which
makes the right-hand map of a short exact sequence with quasi-coherent kernel surjective over the
affine étale charts.  Clause (5) is
`AlgebraicGeometry.Space.isQuasicoherentOnSite_tensorModule` with its two sheafification
conditions supplied at `u`.

The internal Hom of clause (6) is the internal Hom of Stacks 03EM in `Mod(𝒪_X)`,
`AlgebraicGeometry.RingedSite.internalHomSheafSmall`: its sections over an étale chart `U` are
the morphisms `F|_U ⟶ G|_U`, read in the universe `u` because the small étale site is
essentially `u`-small.  Its universe lift is `AlgebraicGeometry.RingedSite.internalHomSheaf`, of
which `AlgebraicGeometry.Space.smallEtaleInternalHom` is the bundled form.  The proof is the
source's: quasi-coherence is local (Stacks 03DN), the restriction of the internal Hom to a slice
is the internal Hom of the restrictions (Stacks 0E8H), on a slice over which `F` has a finite
presentation the internal Hom is a kernel of a map between finite products of copies of `G`, and
the slice of the small étale site of `X` at a chart is the small étale site of the chart, on
which kernels of quasi-coherent modules are quasi-coherent by clause (3).

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03G9](https://stacks.math.columbia.edu/tag/03G9)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 0E8H](https://stacks.math.columbia.edu/tag/0E8H)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u w w'

/- The global instance `Abelian (SheafOfModules.{max u v r w} O)` of the cohomology of modules
leaves a stuck universe constraint against the `𝒪_X`-modules at the universe of the schemes; the
abelian structure used here is the one at the pinned universe. -/
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

namespace AlgebraicGeometry.Space

/-! ### Kernels and finite products on the slice at a chart -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### Clause (3): kernels and cokernels -/

/-- **Stacks 03M1 (3).**  The kernel and the cokernel of a morphism of quasi-coherent
`𝒪_X`-modules on an algebraic space `X` are quasi-coherent. -/
@[stacks 03M1 "(3) the kernel and the cokernel of a morphism of quasi-coherent 𝒪_X-modules are \
quasi-coherent"]
theorem isQuasicoherentOnSite_kernel_and_cokernel {M N : Modules.{u, u} B S hS F hF}
    (f : M ⟶ N) (hM : M.IsQuasicoherentOnSite) (hN : N.IsQuasicoherentOnSite) :
    (kernel f).IsQuasicoherentOnSite ∧ (cokernel f).IsQuasicoherentOnSite := by
  have := isClosedUnderKernels_quasicoherentSheaves_schemeUniverse B S hS F hF
  exact ⟨(SheafOfModules.isQuasicoherentOnSite _).prop_kernel f hM hN,
    isQuasicoherentOnSite_cokernel B S hS F hF f⟩

end AlgebraicGeometry.Space

end
