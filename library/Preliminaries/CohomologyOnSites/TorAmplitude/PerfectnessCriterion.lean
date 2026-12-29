/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/PerfectnessCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.DerivedCategories.StupidTruncation
public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.Perfect.LocalModels
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.ConeOfAMorphism
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FlatnessOfFiniteFreeSummands
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.IteratedSliceFiniteFreeSummands
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FinitePresentationOfSummands
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedLocalApproximations
public import Preliminaries.CohomologyOnSites.TorAmplitude.Defs
public import Preliminaries.CohomologyOnSites.TorAmplitude.PerfectnessFromTorAmplitude
public import Preliminaries.CohomologyOnSites.TorAmplitude.Restriction
import Preliminaries.Tags.StacksAttribute

/-! # The perfectness criterion of Stacks 08G7

Let `(C, O)` be a ringed site and let `T` be a derived tensor product on `D(O)` in the sense of
`DCAG.SheafOfModules.DerivedTensorProduct` (Stacks 06YU). Stacks 08G7 says that an object of
`D(O)` with Tor amplitude in `[a, b]` which is in addition `(a - 1)`-pseudo-coherent is perfect.
This file states that criterion as a proposition and proves it.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.exists_iso_truncGE_and_isFlat_opcycles_of_isZero_X`
  and
  `exists_coveringSieve_isDirectSummandOfFiniteFree_overMap_of_isFinitePresentation` in the same
  namespace: two results of the development restated with a hypothesis moved out of the
  instance arguments; see the implementation notes.

## Implementation notes

**The route.** Perfectness is checked by producing a strictly perfect model above each member of
a covering of each object — Stacks 08G6 (1), in the form
`AlgebraicGeometry.RingedSite.isPerfect_of_forall_coveringFamily_strictlyPerfect`. The
`(a-1)`-pseudo-coherence together with the vanishing of the cohomology of `E` above `b` —
which is the Tor-amplitude hypothesis read through
`DCAG.SheafOfModules.DerivedTensorProduct.isLE_of_hasTorAmplitude` — gives, on a covering,
strictly perfect approximations `α : P ⟶ E|_V` with no terms above degree `b` and invertible on
cohomology above `a - 1`
(`AlgebraicGeometry.RingedSite.exists_local_strictlyPerfect_approximation_boundedAbove`).
Replacing `P` by its brutal truncation `σ^{≥a-1}P` makes it concentrated in `[a-1, b]` without
losing either strict perfection (`DCAG.SheafOfModules.isStrictlyPerfect_stupidTrunc`) or the
approximation property above `a - 1`
(`DCAG.StupidTruncation.isIso_homologyMap_ιStupidTruncGE`). Tor amplitude restricts to the
slice (`DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_derivedRestriction`), so
`DCAG.SheafOfModules.DerivedTensorProduct.exists_iso_truncGE_and_isFlat_opcycles` applies: the
canonical truncation `τ^{≥a}σ^{≥a-1}P` represents `E|_V` and its lowest term, the opcycles
`Coker(P^{a-1} ⟶ P^a)`, is flat. That term is of finite presentation
(`DCAG.SheafOfModules.isFinitePresentation_opcycles`, through Stacks 0H98), so Stacks 08FD —
read on the slice and through restriction along an arrow of the base by
`DCAG.SheafOfModules.exists_coveringSieve_isDirectSummandOfFiniteFree_overMap` — makes it a
direct summand of a finite free module after one more refinement of the covering. On a member
`W ⟶ V` of that refinement the restricted truncation is therefore strictly perfect
(`SheafOfModules.isStrictlyPerfect_truncGE`, fed by
`DCAG.SheafOfModules.restrictOpcyclesAlongIso`) and still represents `E|_W`. The two layers of
coverings are composed by `CategoryTheory.Sieve.bind`, the refinement produced on the slice being
carried back to the base by `CategoryTheory.Sieve.overEquiv` and
`CategoryTheory.GrothendieckTopology.mem_over_iff`.

**Two restatements, and why they are needed.** The same sheaf of modules on a slice has two
spellings — `X.ringSheaf.over V` and `(X.over V).ringSheaf`, equivalently
`DCAG.commRingSheafToRingSheaf (X.O.over V)` — which are definitionally equal but are reached
by different instance paths. A term elaborated at one spelling and a class applied at the other
therefore do not unify at the transparency typeclass synthesis uses, even though they do at the
transparency an ordinary argument is checked with. Both results below are the existing result
with the offending *instance* argument — `CochainComplex.IsStrictlyGE` and
`CochainComplex.IsStrictlyLE` in one case, `SheafOfModules.IsFinitePresentation` in the other —
turned into an ordinary hypothesis, which is all it takes: inside the restatement the instance is
rebuilt in the one context where it is demanded.

**The derived tensor product on the slices.** The proof needs Tor amplitude on each slice, and
Tor amplitude on a slice is measured against a derived tensor product datum *on that slice*; no
datum on `C` measures anything on `C/V`. That datum does not occur in the statement, so it is
not a parameter: it is the derived tensor product of Stacks 06YU,
`DCAG.SheafOfModules.canonicalDerivedTensorProduct`, which exists on each slice under the
hypotheses the statement already carries. The datum `T` on `C` itself does occur — Tor amplitude
is measured against it — and stays, so the criterion is proved for every derived tensor product
and not only for the canonical one.

**Universes.** The sections of the structure sheaf and of the modules live in `Type`. That is
forced, not chosen: perfectness `AlgebraicGeometry.RingedSite.IsPerfect` and pseudo-coherence
`AlgebraicGeometry.RingedSite.IsPseudoCoherentFrom` are both built on `IsStrictlyPerfect`
(Stacks 08FL), which is monomorphic there, and the whole of the perfectness development is
stated at those universes for the same reason.

The two site universes are *expressible* freely, as the statement below shows, but they are not
free for a **proof**: every route to Stacks 08G7 passes through Stacks 08G1 in the direction
that produces a bounded flat representative
(`DCAG.SheafOfModules.DerivedTensorProduct.exists_flatRepresentative_of_hasTorAmplitude`) and
through the flatness of a direct summand of a finite free module
(`DCAG.SheafOfModules.isFlat_of_isDirectSummandOfFiniteFree`), and both are available only
when the sections of the structure sheaf live in `max u v`, that being where the unit law for
the tensor product of `O`-modules is. Together with the pin to `Type` above this forces
`max u v = 0`, that is `RingedSite.{0, 0, 0}`; and since the objects of a slice of a
`RingedSite.{u, v, w}` live in `max u v`, the local statements the proof passes through force
the same. Tor-dimension statements that do have the two site universes free are the ones
measured against a given derived tensor product datum and nothing else, such as
`DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_of_flatRepresentative`.

## References

* [Stacks Project, Tag 08G7](https://stacks.math.columbia.edu/tag/08G7)
* [Stacks Project, Tag 08G6](https://stacks.math.columbia.edu/tag/08G6)
* [Stacks Project, Tag 08FD](https://stacks.math.columbia.edu/tag/08FD)
* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0H98](https://stacks.math.columbia.edu/tag/0H98)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v d

namespace DCAG.SheafOfModules.DerivedTensorProduct

section Proof

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {Z : RingedSite.{0, 0, 0}}
  [HasSheafify Z.J AddCommGrpCat.{0}]
  [Z.J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  [∀ U : Z.C, HasSheafify (Z.J.over U) AddCommGrpCat.{0}]
  [∀ U : Z.C, (Z.J.over U).WEqualsLocallyBijective AddCommGrpCat.{0}]

attribute [local instance] RingedSite.sliceHasSheafify RingedSite.sliceWEqualsLocallyBijective
  RingedSite.sliceRestrictionPreservesFiniteLimits
  RingedSite.sliceRestrictionPreservesFiniteColimits

variable [HasDerivedCategory.{d} (RingedSite.Modules.{0, 0, 0} Z)]
  [hSliceDerived : ∀ U : Z.C,
    HasDerivedCategory.{d} (RingedSite.Modules.{0, 0, 0} (Z.over U))]

attribute [local instance] RingedSite.sliceHasDerivedCategory sliceDerived

variable [(DCAG.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} Z.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} Z.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{0, 0, 0} Z) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor Z.O) (ComplexShape.up ℤ)]
  [∀ U : Z.C, (DCAG.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} (Z.over U).O).Additive]
  [∀ (U : Z.C) M,
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{0, 0, 0, 0, 0} (Z.over U).O).obj M).Additive]
  [∀ (U : Z.C) (K L : CochainComplex (RingedSite.Modules.{0, 0, 0} (Z.over U)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor (Z.over U).O) (ComplexShape.up ℤ)]

attribute [local instance] sliceTensorAdditive sliceTensorObjAdditive sliceHasMapBifunctor

variable
  [∀ U : Z.C, (Z.J.over U).HasSheafCompose (forget₂ CommRingCat.{0} RingCat.{0})]
  [∀ U : Z.C, (Z.J.over U).HasSheafCompose (forget₂ RingCat.{0} AddCommGrpCat.{0})]
  [∀ (U : Z.C) (W : Over U), HasWeakSheafify ((Z.J.over U).over W) AddCommGrpCat.{0}]
  [∀ (U : Z.C) (W : Over U),
    ((Z.J.over U).over W).WEqualsLocallyBijective AddCommGrpCat.{0}]
  [∀ (U : Z.C) (W : Over U),
    ((Z.J.over U).over W).HasSheafCompose (forget₂ RingCat.{0} AddCommGrpCat.{0})]

/-- **Stacks 08FD on a slice, read through `SheafOfModules.overMap`, with the
finite-presentation hypothesis given explicitly** rather than as an instance.

`DCAG.SheafOfModules.exists_coveringSieve_isDirectSummandOfFiniteFree_overMap` asks for
`SheafOfModules.IsFinitePresentation` as an instance, and typeclass synthesis does not cross
between the two spellings of the structure sheaf of a slice; see the implementation notes of
this file. -/
theorem exists_coveringSieve_isDirectSummandOfFiniteFree_overMap_of_isFinitePresentation
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [∀ T : C, HasSheafify (J.over T) AddCommGrpCat.{max u v}]
    [∀ T : C, (J.over T).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [∀ T : C, (J.over T).HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
    [∀ T : C, (J.over T).HasSheafCompose (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
    (U : C)
    [∀ T : Over U, HasWeakSheafify ((J.over U).over T) AddCommGrpCat.{max u v}]
    [∀ T : Over U, ((J.over U).over T).WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    [∀ T : Over U, ((J.over U).over T).HasSheafCompose
      (forget₂ RingCat.{max u v} AddCommGrpCat.{max u v})]
    (O : Sheaf J CommRingCat.{max u v})
    (F : _root_.SheafOfModules.{max u v} (commRingSheafToRingSheaf (O.over U)))
    (hfp : F.IsFinitePresentation) (hF : DCAG.SheafOfModules.IsFlat (O := O.over U) F)
    (W₀ : Over U) :
    ∃ S : Sieve W₀, S ∈ (J.over U) W₀ ∧ ∀ {W : Over U} (g : W ⟶ W₀), S g →
      IsDirectSummandOfFiniteFree ((commRingSheafToRingSheaf O).over W.left)
        ((_root_.SheafOfModules.overMap.{max u v}
          (commRingSheafToRingSheaf O) W.hom).obj F) :=
  have := hfp
  exists_coveringSieve_isDirectSummandOfFiniteFree_overMap U O F hF W₀

/-- Restriction along an arrow of the site preserves finite limits, by Stacks 04IX. -/
local instance critPreservesFiniteLimitsOverMap {U V : Z.C} (g : V ⟶ U) :
    PreservesFiniteLimits
      (_root_.SheafOfModules.overMap.{0} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) g) :=
  DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteLimits g

/-- Restriction along an arrow of the site preserves finite colimits, by Stacks 04IX. -/
local instance critPreservesFiniteColimitsOverMap {U V : Z.C} (g : V ⟶ U) :
    PreservesFiniteColimits
      (_root_.SheafOfModules.overMap.{0} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) g) :=
  DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteColimits g

end Proof

end DCAG.SheafOfModules.DerivedTensorProduct

end
