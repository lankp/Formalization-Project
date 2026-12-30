/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/OnARingedSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedCharacterization
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Tor amplitude on a ringed space

Tag 08CQ characterises the perfect objects of `D(O_X)` on a ringed space as those which are
pseudo-coherent and locally of finite Tor dimension. This file states the Tor-amplitude conditions
of Tag 08CG against the derived tensor product of Tag 06YU, and constructs the local derived
approximations of a perfect complex in the sense of Tag 08CC part (1).

## Main definitions

* `DCAG.Cohomology.TorAmplitude.derTensor`: the derived tensor product on `D(O_X)` for a ringed
  space, obtained from the ringed-site construction of Tag 06YU at the site of opens of `X`.
* `DCAG.Cohomology.TorAmplitude.HasTorAmplitude`,
  `DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension`,
  `DCAG.Cohomology.TorAmplitude.LocallyHasFiniteTorDimension` and
  `DCAG.Cohomology.TorAmplitude.HasTorDimensionLE`: the four clauses of Tag 08CG, stated
  against `derTensor`.

## Implementation notes

The derived tensor product is not a hypothesis: `derTensor` is
`DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct` at `X.sheaf`, whose comparison
fields compute it from K-flat representatives.

The instance `HasDerivedCategory` is registered by hand at the spelling
`DCAG.DerivedTensor.RingedSite.Modules X.sheaf`, which is `OXMod X` by `rfl`: an instance at one
spelling of a non-reducible definition does not fire at the other.

The universes of the space, its structure sheaf and its modules coincide, while the hom universe
of the derived category stays independent.

`exists_local_derived_approximation_of_model` takes its model data in binders and is proved as a
term, and `exists_local_derived_approximation_of_isPerfectComplex` takes the cover apart with
`Exists.choose` rather than `obtain`: destructuring with `obtain` against the dependent goal makes
`cases` build a motive and forces the `HasDerivedCategory` instances under the binder through
`whnf`, which exhausts the default heartbeat budget.

## References

* [Stacks Project, Tag 08CQ](https://stacks.math.columbia.edu/tag/08CQ)
* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect

namespace DCAG.Cohomology.TorAmplitude

universe u d d' v₁ u₁

section TorAmplitude

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u} X)]

/-- `HasDerivedCategory` for `DCAG.DerivedTensor.RingedSite.Modules X.sheaf`, which is
`OXMod X` by `rfl`. -/
local instance hasDerivedCategoryModules :
    HasDerivedCategory.{d} (DCAG.DerivedTensor.RingedSite.Modules X.sheaf) :=
  inferInstanceAs (HasDerivedCategory.{d} (OXMod.{u} X))

/-- The derived tensor product on `D(O_X)` for a ringed space `X`: the canonical derived tensor
product of the ringed site of opens of `X`. -/
@[sga "4½ Etat_0 6.2" "ringed space ⊗^L", sga "4 XVII 4.1.7" "(i), ringed space",
  stacks 06YH "the derived tensor product on a ringed space, with its exactness"]
def derTensor (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u} X)] :
    DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.{d, u} X.sheaf :=
  DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.sheaf

/-- An object of `D(O_X)` has Tor amplitude in `[a, b]` when its derived tensor product with
every `O_X`-module, placed in degree `0`, has vanishing cohomology in every degree outside
`[a, b]`. -/
@[stacks 08CG "tor amplitude in an interval, at the derived tensor product of Tag 06YU",
  sga "6 I 5.2" "Tor-amp(F) ⊂ [m,n]",
  sga "4½ Rapport 4.5" "sheaf tor-dimension ≤ r", sga "4 XVII 4.1.9" "ringed space, (i)"]
def HasTorAmplitude (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u} X)]
    (E : DerivedCategory (OXMod.{u} X)) (a b : ℤ) : Prop :=
  ∀ (F : OXMod.{u} X) (i : ℤ), i ∉ Set.Icc a b →
    IsZero ((DerivedCategory.homologyFunctor (OXMod.{u} X) i).obj
      (((derTensor X).tensor.obj E).obj
        ((DerivedCategory.singleFunctor (OXMod.{u} X) 0).obj F)))

/-- An object of `D(O_X)` has finite Tor dimension when it has Tor amplitude in some interval
`[a, b]`. -/
@[stacks 08CG "finite tor dimension, at the derived tensor product of Tag 06YU",
  sga "6 I 5.2" "finite flat amplitude",
  sga "4½ Rapport 4.5" "sheaf case, finite"]
abbrev HasFiniteTorDimension (X : RingedSpace.{u, u}) [HasDerivedCategory.{d} (OXMod.{u} X)]
    (E : DerivedCategory (OXMod.{u} X)) : Prop :=
  ∃ a b : ℤ, HasTorAmplitude X E a b

/-- Restriction of `O_X`-modules to an open preserves finite limits. -/
local instance restrictModules_preservesFiniteLimits (X : RingedSpace.{u, u})
    (U : Opens X.carrier) : PreservesFiniteLimits
      (AlgebraicGeometry.RingedSpace.PseudoCoherence.restrictModules X U) :=
  DCAG.StrictlyPerfect.LocalRepresentation.restrictModules_preservesFiniteLimits X U

/-- Restriction of `O_X`-modules to an open preserves finite colimits. -/
local instance restrictModules_preservesFiniteColimits (X : RingedSpace.{u, u})
    (U : Opens X.carrier) : PreservesFiniteColimits
      (AlgebraicGeometry.RingedSpace.PseudoCoherence.restrictModules X U) :=
  inferInstance

/-- An object of `D(O_X)` locally has finite Tor dimension when its restriction to each member of
some open cover has finite Tor dimension. -/
@[stacks 08CG "locally finite tor dimension, at the Tag 06YU tensor on each open subspace"]
def LocallyHasFiniteTorDimension (X : RingedSpace.{u, u})
    [HasDerivedCategory.{d} (OXMod.{u} X)]
    [∀ U : Opens X.carrier,
      HasDerivedCategory.{d'} (OXMod.{u} (X.restrict U.isOpenEmbedding))]
    (E : DerivedCategory (OXMod.{u} X)) : Prop :=
  ∃ (I : Type u) (U : I → Opens X.carrier), iSup U = ⊤ ∧
    ∀ i : I, HasFiniteTorDimension (X.restrict (U i).isOpenEmbedding)
      ((AlgebraicGeometry.RingedSpace.PseudoCoherence.restrictModules X
        (U i)).mapDerivedCategory.obj E)

end TorAmplitude

end DCAG.Cohomology.TorAmplitude

end
