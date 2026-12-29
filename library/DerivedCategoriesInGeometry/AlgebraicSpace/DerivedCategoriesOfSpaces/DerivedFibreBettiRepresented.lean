/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedFibreBettiRepresented.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedFibreBettiNumbers
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedDerivedPullbackQuasicoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import Preliminaries.CohomologyOnSites.PerfectToPseudoCoherentGeneral
public import Preliminaries.CohomologyOfSheaves.Perfect.DerivedStalk.DerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreBettiBaseChange
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import SchemeTheory.EtaleCohomology.CechComparison.AssociatedModuleOnCoarserTopologies
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.Comparison
public import SchemeTheory.EtaleCohomology.Topologies.FpqcSmallEtaleSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import Mathlib.CategoryTheory.Sites.Equivalence
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiLimits
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.PropertiesOfSchemes.SpecFieldModules
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality

/-!
# Derived fibres on a scheme regarded as an algebraic space

Let `T` be a scheme in the big fppf site over `S` and let `ω` be an object of `D(𝒪_T)`.  The
algebraic space `h_T` represented by `T` has the small étale site of `T` as its small étale site,
and `ε^*ω` is an object of `D(𝒪_{h_T})`, where `ε^*` is the associated-module functor of
Stacks 03DU (4) on derived categories.  A field-valued point `p : Spec(k) ⟶ h_T` is a morphism of
schemes `r : Spec(k) ⟶ T`.  This file proves that the étale derived fibre of `ε^*ω` at `p` is the
Zariski derived fibre of `ω` along `r`:

`dim_k H^n(Lp^*(ε^*ω)) = dim_k H^n(Lr^*ω) = dim_{κ(t)} H^n(ω ⊗^𝐋 κ(t))`,

`t` being the image of the closed point.  Consequently, for an object `K` of `D(𝒪_Y)` with
quasi-coherent cohomology on an algebraic space `Y` — in particular for a perfect `K` — the
derived-fibre Betti numbers at a field-valued point depend only on the point of `|Y|` it
represents (Stacks 03BU).

## Main results

* `AlgebraicGeometry.Space.derivedCategoryB_of_isPerfect`: a perfect object of `D(𝒪_Y)` has
  quasi-coherent cohomology.

## Implementation notes

The comparison of derived fibres has three steps.  First, `Lp^*(ε^*ω) ≅ ε^*(Lr^*ω)`: a K-flat
complex with flat terms representing `ω` is carried by `ε^*` to one representing `ε^*ω`
(`AlgebraicGeometry.Space.isKFlat_representedAssociatedModule`), so both derived pullbacks are
computed degreewise and the degreewise square
`AlgebraicGeometry.Space.representedAssociatedModulePullbackComplexIso` applies.  Second, `ε^*`
is exact and commutes with cohomology.  Third, the sections over the identity chart of `ε^*G`
for a quasi-coherent `G` are the global sections of `G`, compatibly with the action of
`Γ(T, 𝒪_T)` (`AlgebraicGeometry.Space.representedAssociatedModuleIdChartAddEquiv_smul`); over a
field every module is quasi-coherent.  The passage from `r` to the residue field `κ(t)` is the
invariance of dimension under extension of the field,
`AlgebraicGeometry.SpecField.finrank_derivedPullback`.

The comparison needs no hypothesis on `ω`.  On an arbitrary algebraic space the independence of
the representative uses that `Lp^*K` has quasi-coherent cohomology (Stacks 08F4), so that by
Stacks 071Q it is `ε^*ω` on the field spectrum.

## References

* [Stacks Project, Tag 03BU](https://stacks.math.columbia.edu/tag/03BU)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 08F4](https://stacks.math.columbia.edu/tag/08F4)
* [Stacks Project, Tag 08JL](https://stacks.math.columbia.edu/tag/08JL)
* [Stacks Project, Tag 0BDI](https://stacks.math.columbia.edu/tag/0BDI)
* [Stacks Project, Tag 0D1Y](https://stacks.math.columbia.edu/tag/0D1Y)
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace AlgebraicGeometry

/-! ### Modules on the spectrum of a field -/

variable {R : CommRingCat.{u}}

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
/- The standard model of the derived category is forced by
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullback`. -/
attribute [local instance 10000] HasDerivedCategory.standard

/-! ### Independence of the representative -/

/-- **A perfect object of `D(𝒪_Y)` has quasi-coherent cohomology**: it is `m`-pseudo-coherent
for every `m` (`AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_of_isPerfect_general`), and
the cohomology of an `m`-pseudo-coherent object above degree `m` is quasi-coherent
(Stacks 08JL). -/
theorem derivedCategoryB_of_isPerfect (Y : AlgebraicSpaces B S hS)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (hK : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect K) :
    DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))) K :=
  fun i => isQuasicoherentOnSite_homology_of_isPseudoCoherentFrom' B S hS Y.1 Y.2 K
    (i - 1) i (RingedSite.isPseudoCoherentFrom_of_isPerfect_general _ hK (i - 1)) (by omega)

end Space

end AlgebraicGeometry

end
