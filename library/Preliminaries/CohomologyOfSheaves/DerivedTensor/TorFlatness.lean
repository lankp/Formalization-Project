/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedTensor/TorFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.MoreOnAlgebra.Homology.SpectralSequence.Tor
public import Preliminaries.MoreOnAlgebra.KFlat.ProjectiveResolution
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.OnARingedSpace
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.Basic
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.StalkTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.TorOneAndSkyscraper
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.FlatIffTorOne
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedTensorStalk
public import Preliminaries.SheavesOfModules.StalkTensorRing
import Preliminaries.Tags.StacksAttribute

/-!
# Tor measures the deviation of flatness

Let `(X, 𝒪_X)` be a ringed space and `ℱ` an `𝒪_X`-module. This file proves that `ℱ` is flat
exactly when the sheaf `Tor_1^{𝒪_X}(ℱ, 𝒢)` of [Stacks, Tag 08BP] vanishes for every
`𝒪_X`-module `𝒢`. This is [Stacks, Tag 08BQ], clause (2) being the tag's own `Tor_1`:
`DCAG.Cohomology.tor X 1 ℱ 𝒢`, the degree `-1` cohomology of `ℱ ⊗^{L}_{𝒪_X} 𝒢`.

## Main results

* `AlgebraicGeometry.SheafOfModules.isZero_homologyFunctor_obj_iff_forall_stalk`: a single
  cohomology sheaf of an object of `D(𝒪_X)` vanishes exactly when it vanishes at every stalk.

## Implementation notes

### The two `Tor`s, and why the identification was the missing step

Two notions of `Tor_1` are in play. The source's, Tag 08BP, is the sheaf
`H^{-1}(ℱ ⊗^{L}_{𝒪_X} 𝒢)`, which in this development is `DCAG.Cohomology.tor X 1 ℱ 𝒢`. The
other is the stalkwise, module-theoretic one `OXModule.Tor1Stalk`, over the local rings
`𝒪_{X,x}`, for which `OXModule.flatStalkwise_iff_forall_tor1` already proved the equivalence
with stalkwise flatness. `OXModule.flat_iff_tor1_eq_zero` is that equivalence composed with
Tag 05NE, and on its own it is strictly weaker than Tag 08BQ: it says nothing about the sheaf
`Tor_1` the tag's clause (2) is about. The identification of the two is what this file supplies,
and `DCAG.Cohomology.flat_iff_forall_isZero_tor` is the resulting statement of the tag.

The chain, at a point `x`, is: vanishing of a sheaf is stalkwise
(`AlgebraicGeometry.SheafOfModules.isZero_iff_forall_isZero_stalkFunctor_obj`, Tag 01AG); the
stalk functor is exact, so it commutes with `H^{-1}`
(`CategoryTheory.Functor.mapDerivedCategoryHomologyIso`); taking stalks carries the derived
tensor product of Tag 06YU to the canonical one over the stalk ring
(`DCAG.SheafOfModules.DerivedTensorStalk.derivedTensorStalkIso`, the derived form of
Tag 01CB); and `H^{-p}` of the derived tensor product of two modules over a commutative ring is
their `Tor_p` (`DCAG.DerivedTensor.homologyIsoTor`).

### The two stalk rings

A ringed space has two stalk rings at a point and they are not the same type: the colimit of
`𝒪_X` taken in `CommRingCat`, which `OXModule.stalk` and Tag 05NE are stated over, and the
colimit taken in `RingCat` after composing with `forget₂`, which is what the sheaf-of-modules
stalk functor and the derived tensor product of
`DCAG.SheafOfModules.DerivedTensorStalk` are formed relative to. The underlying abelian group
of the module stalk is literally the same in both; only the ring acting differs, and the two
actions correspond under `SemilinearStalk.commStalkRingEquiv`
(`AlgebraicGeometry.SheafOfModules.commStalk_smul_eq`). `flat_stalk_ringCat_iff_commRingCat`
moves `Module.Flat` across that gap.

Two things about that step are worth recording, because both cost real time to establish.

*Mathlib has no flatness transfer along a ring isomorphism at all* — there is no
`Module.Flat.of_ringEquiv` and no `Flat.congr`; every Mathlib transfer lemma
(`Module.Flat.of_linearEquiv`, `Module.Flat.equiv_iff`) keeps the base ring fixed.
`AlgebraicGeometry.SheafOfModules.isFlat_of_ringEquiv` is this repository's own and is the only
ring-changing one in the tree, so it is what the step below uses. (The repository also has
`Module.Flat.of_semilinearEquiv`, which is the same fact in the shape that bundles an additive
isomorphism; `isFlat_of_ringEquiv` is the special case of one carrier with two actions, which is
the case here.)

*The scalar-agreement input is universe-trapped, and is duplicated eight times over.* The lemma
wanted is "the two stalk actions agree through `SemilinearStalk.commStalkRingEquiv`". Its
original, `SemilinearStalk.comm_smul_eq`
(`library/Preliminaries/SheavesOnSpaces/Functors/Module/SemilinearStalk.lean:359`), writes the
stalk's
abelian group as `Ab.{u}` with the universe left implicit, so it elaborates at `0` and the lemma
speaks only about spaces in `Type`; it cannot be applied at `TopCat.{u}`. The copy used here is
`AlgebraicGeometry.SheafOfModules.commStalk_smul_eq`
(`library/Preliminaries/SheavesOfModules/StalkTensorRing.lean:96`), which is universe-correct. Six
further copies of the same statement exist, three public and three private, each re-proved by
the same germ-chasing argument:
`AlgebraicGeometry.StalkFiniteType.RingCatStalk.comm_smul_eq` (`:88`, universe-correct),
`DCAG.SheafOfModules.TensorStalkRingedSpace.commStalk_smul_eq`
(`library/Preliminaries/SheavesOfModules/Generators/TensorGloballyGenerated.lean:57`, at a
`RingedSpace`), and the private `comm_smul_eq_universe`
(`library/SchemeTheory/MorphismsOfSchemes/Flat/IsoTransport.lean:65`), `comm_smul_eq_at_stalk`
(`library/SchemeTheory/PropertiesOfSchemes/FiniteLocallyFreeTFAE.lean:306`), `commStalk_smul_eq`
(`StacksFrontier/AlgebraicGeometry/Chow/PeriodicComplexHomologyCycles.lean:995`) and
`exists_commStalk_smul_eq`
(`library/SchemeTheory/ConstructionsOfSchemes/ProjectiveFromSections/FreePresentation.lean:118`).
Only
`StalkTensorRing`'s and `RingCatStalk`'s are usable at a general universe. Anything new should
use `StalkTensorRing`'s and the rest should be retired onto it.

`flat_stalk_ringCat_iff_commRingCat` is stated at the presheaf spelling
`R ⋙ forget₂ CommRingCat RingCat`, which is the one `DCAG.StalkTensor.commRing_stalk` is
keyed on, so that the commutativity of the `RingCat`-valued stalk is found by synthesis.

For the same reason the stalkwise statements below are phrased over a sheaf of commutative rings
on `Opens X` — the ringed-site form — and not over an `AlgebraicGeometry.RingedSpace`; the
implementation notes of `Preliminaries.SheavesOfModules.StalkTensor` explain why no
`RingedSpace`-keyed `CommRing` instance for the stalk can exist. Consequently the ringed-space
statement of the tag mentions no stalk ring at all: `DCAG.Cohomology.flat_iff_forall_isZero_tor`
is phrased entirely in `OXModule.Flat` and `DCAG.Cohomology.tor`, and the stalk rings appear
only inside its proof, where the site lemmas are instantiated at `X.sheaf` and arrive with their
instances already resolved.

The stalk-level derived category is `CategoryTheory.HasDerivedCategory.standard`, because
`CochainComplex.DerivedTensor.canonicalDerivedTensorProduct` bakes that model in; the model on
`X` stays a binder.

### Why the exactness of the stalk functor is seated by hand

Nothing about the stalk functor is reproved below; every local binding names evidence that
already exists — `AlgebraicGeometry.SheafOfModules.stalkFunctor_additive`,
`AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits` and
`AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits`, Tag 01AH — and hands it to
the elaborator as an explicitly typed term, in the signature where the statement needs it and in
the proof otherwise. No name is introduced for any of them. Each of those three is stated for an
opaque sheaf of rings `𝒪`, so its discrimination-tree key carries `𝒪.obj`; but
`DCAG.SheafOfModules.Tensor.ringSheaf` is an `abbrev` whose body is a `Sheaf` literal, so in
`(ringSheaf R).obj` the projection iota-reduces to `R.obj ⋙ forget₂ CommRingCat RingCat` while
the key is being computed. The two keys therefore disagree — the source and target categories
are implicit *type* arguments of `CategoryTheory.Functor.Additive` and of
`PreservesFiniteLimits`, hence part of the key — and instance *lookup* never offers the general
instance even though applying it succeeds. This is what the `letI`s of
`Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedTensorStalk` do for the same
statements there.

The `CategoryTheory.GrothendieckTopology.WEqualsLocallyBijective` seatings are a different
matter and are not a spelling problem: that instance is found, in about 1500 heartbeats. But
`DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct` asks for
`∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj M).Additive`, and that is a single
synthesis goal inside whose binder the same search is repeated for every candidate tried, so the
20000-heartbeat typeclass budget is spent before any of them is settled. Having it in the local
context, where synthesis finds it without search, keeps the goal inside the budget; the limit
itself is untouched.

## References

* [Stacks Project, Lemma 20.26.16 (Tag 08BQ)](https://stacks.math.columbia.edu/tag/08BQ)
* [Stacks Project, Tag 08BP](https://stacks.math.columbia.edu/tag/08BP)
* [Stacks Project, Tag 05ND](https://stacks.math.columbia.edu/tag/05ND)
* [Stacks Project, Tag 05NE](https://stacks.math.columbia.edu/tag/05NE)
* [Stacks Project, Lemma 17.5.2 (Tag 01AG)](https://stacks.math.columbia.edu/tag/01AG)
* [Stacks Project, Lemma 17.16.1 (Tag 01CB)](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u d d'

namespace AlgebraicGeometry.SheafOfModules

/-! ### A single cohomology sheaf vanishes exactly when it vanishes on stalks -/

section SingleDegree

variable {X : TopCat.{u}}
  (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasDerivedCategory.{d} (_root_.SheafOfModules.{u} O)]
  [∀ x : X, HasDerivedCategory.{d'}
    (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x))]

/-- **One cohomology sheaf at a time, detected on stalks.** For an object `E` of `D(O)` the
sheaf `H^i(E)` is zero exactly when `H^i(E_x)` is zero for every point `x`.

This is the single-degree companion of
`AlgebraicGeometry.SheafOfModules.isZero_homology_iff_forall_stalk`, which asks for the
vanishing in every degree outside an interval and so cannot isolate one degree: the complement
of an interval of integers is never a single point. Both are the same two steps —
`isZero_iff_forall_isZero_stalkFunctor_obj` (Tag 01AG) and the commutation of an exact functor
with the homology of the derived category. -/
theorem isZero_homologyFunctor_obj_iff_forall_stalk
    (E : DerivedCategory (_root_.SheafOfModules.{u} O)) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) i).obj E) ↔
      ∀ x : X, IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((stalkFunctor O x).mapDerivedCategory.obj E)) := by
  rw [isZero_iff_forall_isZero_stalkFunctor_obj]
  exact forall_congr' fun x =>
    (Iso.isZero_iff (((stalkFunctor O x).mapDerivedCategoryHomologyIso i).app E)).symm

end SingleDegree

end AlgebraicGeometry.SheafOfModules

end
