/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Support/ZeroDimensionalTestModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import Mathlib.Topology.KrullDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Coherent modules with zero-dimensional support, and coherence of cohomology in every degree

Two ingredients for hypotheses quantified over the coherent `𝒪_X`-modules `ℱ` with
`dim (Supp ℱ) = 0`.

The first produces such modules. For an ideal sheaf `ℐ` on a locally Noetherian scheme `X` and
`t ≥ 1`, the `𝒪_X`-module `𝒪_X/ℐ^t` — the direct image of the structure sheaf of the closed
subscheme cut out by `ℐ^t` — is coherent with support the support of `ℐ`. Taking for `ℐ` the
vanishing ideal sheaf of a closed point `x` gives, for each `t ≥ 1`, a coherent module `𝒪_X/𝔪_x^t`
whose support is exactly `{x}`, hence of topological Krull dimension zero.

The second concerns the cohomology sheaves of a pseudo-coherent, in particular of a perfect,
object of `D(𝒪_X)`: on a locally Noetherian scheme every `H^i` is coherent, hence of finite type,
with no restriction to the top nonvanishing degree.

## Main results

* `AlgebraicGeometry.isCoherent_homology_of_isPseudoCoherent` and
  `AlgebraicGeometry.isFiniteType_homology_of_isPseudoCoherent`: on a locally Noetherian scheme
  the cohomology sheaves of a pseudo-coherent object of `D(𝒪_X)` are coherent, hence of finite
  type, in every degree.
* `AlgebraicGeometry.isCoherent_homology_of_isPerfect` and
  `AlgebraicGeometry.isFiniteType_homology_of_isPerfect`: the same for a perfect object.

## Implementation notes

The support of `𝒪_X/ℐ^t` is computed through `DCAG.Chow.supp_pushforwardStructureSheaf`: the
support of the direct image of the structure sheaf along a closed immersion is the range of that
immersion, which for `(ℐ^t).subschemeι` is the support of `ℐ^t`, and powers of an ideal sheaf
have the same support as the ideal sheaf itself.

Coherence of `H^i` in every degree combines two results, neither of which gives it alone:
`AlgebraicGeometry.isCoherent_homology_of_isPseudoCoherentFrom` needs quasi-coherence of all the
cohomology sheaves, and `AlgebraicGeometry.isQuasicoherentDerived_of_isPseudoCoherent` supplies
exactly that for a pseudo-coherent object. Pseudo-coherence gives `m`-pseudo-coherence for every
`m`, so the degree in question is never below the approximation degree and no truncation argument
is needed. The derived category is read at `CategoryTheory.HasDerivedCategory.standard`, the
model at which the quasi-coherence input is consumed.

## References

* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
* [Stacks Project, Tag 08E5](https://stacks.math.columbia.edu/tag/08E5)
* [Stacks Project, Tag 08E8](https://stacks.math.columbia.edu/tag/08E8)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u d

namespace AlgebraicGeometry

/-! ### Coherent modules supported on the support of an ideal sheaf -/

variable {X : Scheme.{u}}

/-! ### Coherence of the cohomology sheaves in every degree -/

attribute [local instance] HasDerivedCategory.standard

/-- **The cohomology sheaves of a pseudo-coherent object of `D(𝒪_X)` on a locally Noetherian
scheme are coherent in every degree.**

A pseudo-coherent object is `m`-pseudo-coherent for every `m`, and it has quasi-coherent
cohomology in every degree by [Stacks, Tag 08E5], which is the input that [Stacks, Tag 08E8]
needs to turn `m`-pseudo-coherence into coherence of `H^i` for `i ≥ m`. -/
theorem isCoherent_homology_of_isPseudoCoherent (X : Scheme.{u}) [IsLocallyNoetherian X]
    (E : DerivedCategory X.Modules)
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsCoherent := by
  have hqc : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsQuasicoherent :=
    isQuasicoherentDerived_of_isPseudoCoherent X E hE
  exact isCoherent_homology_of_isPseudoCoherentFrom X E i hqc
    (RingedSpace.IsPseudoCoherent.isPseudoCoherentFrom hE i) i le_rfl

/-- **The cohomology sheaves of a perfect object of `D(𝒪_X)` on a locally Noetherian scheme are
coherent in every degree**: a perfect object is pseudo-coherent. -/
theorem isCoherent_homology_of_isPerfect (X : Scheme.{u}) [IsLocallyNoetherian X]
    (E : DerivedCategory X.Modules)
    (hE : RingedSpace.IsPerfect (X := X.toRingedSpace) E) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsCoherent :=
  isCoherent_homology_of_isPseudoCoherent X E hE.isPseudoCoherent i

/-- **The cohomology sheaves of a perfect object are coherent in every degree**, with
perfectness read in the `DCAG.Cohomology.PerfectComplexes` spelling of [Stacks, Tag 08CM]. -/
theorem isCoherent_homology_of_isPerfect' (X : Scheme.{u}) [IsLocallyNoetherian X]
    (E : DerivedCategory X.Modules)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect
      (X := X.toRingedSpace) E) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsCoherent :=
  isCoherent_homology_of_isPerfect X E hE i

end AlgebraicGeometry

end
