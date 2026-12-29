/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/HyperplaneTwistSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.IdealPowerCohomologySequence
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower

/-!
# The hyperplane restriction sequence after a Serre twist

Let `i : H ⟶ X` be a closed immersion of schemes, let `L` be an invertible `𝒪_X`-module playing
the role of `𝒪(1)`, write `F(d) = F ⊗_{𝒪_X} L^{⊗ d}` and let `𝒢 = i^*ℱ`.  Suppose given a short
exact sequence

`0 ⟶ ℱ(-1) ⟶ ℱ ⟶ i_*𝒢 ⟶ 0`

— the conclusion of [Stacks, Tag 08A0].  [Stacks, Tag 0EGK] observes that for every `d ∈ ℤ`
there is a corresponding short exact sequence

`0 ⟶ ℱ(d - 1) ⟶ ℱ(d) ⟶ i_*(𝒢(d)) ⟶ 0`,

because tensoring by `L^{⊗ d}` is an exact functor and because the projection formula
([Stacks, Tag 01E8], here through the closed-immersion case
`DCAG.AffineProjectionFormula.closedImmersionProjectionFormulaIso`) identifies
`i_*(𝒢(d))` with `i_*𝒢 ⊗_{𝒪_X} L^{⊗ d}`; and that the associated long exact cohomology sequence

`H^j(X, ℱ(d-1)) ⟶ H^j(X, ℱ(d)) ⟶ H^j(H, 𝒢(d)) ⟶ H^{j+1}(X, ℱ(d-1))`

has its third term computed *on `H`*, because a closed immersion is affine and so
[Stacks, Tag 089W] applies.  Finally, on projective space the hyperplane is itself a projective
space and the twists match up: `𝒪_H(d) = i^*𝒪_{ℙⁿ_k}(d)`.

## Main definitions

* `DCAG.AlgebraicGeometry.HyperplaneTwistSequence.tensorRightModules` and
  `tensorRightModulesObjIso`: tensoring on the right by an `𝒪_X`-module, as an endofunctor of
  `X.Modules`, and the identification of its value at `ℱ` with the twist `ℱ(d)`.
* `DCAG.AlgebraicGeometry.HyperplaneTwistSequence.twistedSequence`: **the twisted hyperplane
  restriction sequence** `0 ⟶ ℱ(d-1) ⟶ ℱ(d) ⟶ i_*(𝒢(d)) ⟶ 0`, as a `ShortComplex`.
* `DCAG.AlgebraicGeometry.HyperplaneTwistSequence.cohomologyToHyperplaneMap` and
  `cohomologyConnectingMap`: the two maps of the displayed long exact sequence whose target,
  respectively source, is cohomology on `H`.

## Main results

* `DCAG.AlgebraicGeometry.HyperplaneTwistSequence.pushforwardTwistModuleIso`: **the projection
  formula clause**, `i_*𝒢 ⊗_{𝒪_X} L^{⊗ d} ≅ i_*(𝒢(d))`.
* `DCAG.AlgebraicGeometry.HyperplaneTwistSequence.shortExact_twistedSequence`: **the twisted
  short exact sequence is short exact**, tensoring by an invertible module being an equivalence
  and hence exact.
* `DCAG.AlgebraicGeometry.HyperplaneTwistSequence.cohomologyHyperplaneIso`:
  `H^j(X, i_*(𝒢(d))) ≅ H^j(H, 𝒢(d))`, which is [Stacks, Tag 089W] at the twisted module.

[Stacks, Tag 0EGK] itself, for the hyperplanes of `ℙⁿ_k` over an infinite field, is
`AlgebraicGeometry.exists_hyperplane_twistedSequence_cohomology` in
`StacksFrontier/AlgebraicGeometry/Variety/Projective/HyperplaneTwistUnconditional.lean`, which feeds
the results above the hyperplane of [Stacks, Tag 089Z] and the sequence of [Stacks, Tag 08A0].

## Implementation notes

**Everything here is stated for an arbitrary closed immersion `i : H ⟶ X` and an arbitrary
invertible `𝒪_X`-module `L`**, which is the generality the arguments need: none of them uses
that `X` is a projective space, that `H` is a hyperplane or that the untwisted sequence comes
from multiplication by a global section of `𝒪(1)`.  At that generality the degree-one twist
comparison `φ : ℙⁿ⁻¹_k ≅ H` of [Stacks, Tag 089Z] and the untwisted sequence
`0 ⟶ ℱ(-1) ⟶ ℱ ⟶ i_*𝒢 ⟶ 0` of [Stacks, Tag 08A0] are data of the morphism rather than
consequences of it — there is no projective space to apply either tag to — so they are the
arguments `h089Z` and `f`, `g`, `w`, `hS` of the lemmas below.
`StacksFrontier/AlgebraicGeometry/Variety/Projective/HyperplaneTwistUnconditional.lean` specialises
them to the hyperplanes of `ℙⁿ_k` over an infinite field, where both come from this chapter's own
[Stacks, Tag 089Z] and [Stacks, Tag 08A0], and is where [Stacks, Tag 0EGK]'s sequence clauses
are registered.

**Ampleness-theory spellings are used for the tensor product and the tensor powers.**
`DCAG.RelativeVeryAmple.tensorModules` and `DCAG.Ample.tensorPowModule` are the spellings in
which the multiplication isomorphism `𝒪(a) ⊗ 𝒪(b) ≅ 𝒪(a+b)` and the identification
`𝒪(1)^{⊗ d} ≅ 𝒪(d)` of `Constructions/ProjTwistTensorPow.lean` are available; the former is
definitionally `DCAG.RingedSpace.tensorSheaf`, which is where the projection formula and the
associativity constraint `DCAG.SheafOfModules.tensorSheafAssociator` live, so no bridge is
needed.  `isInvertibleModule_schemeModulesPullback` restates Tag 0B8L at
`AlgebraicGeometry.Scheme.Modules.pullback` rather than at the definitionally equal
`RingedSpaceModuleAdjunction.modulePullback`, because instance search does not unfold the
former.

**`twistedSequence` is an `abbrev`, and `tensorRightModulesObjIso` is the identity.**  Tensoring
on the right by `L^{⊗ d}` as a *functor* and the twist `ℱ(d)` as an *object* are the same thing,
but not by the same expression, and a composite one of whose factors is stated at the one
spelling and the other at the other is not type-correct at the transparency `rw` and `simp`
check their rewrites at, which makes those tactics fail on goals that typecheck.  So the
identification is made explicit by `tensorRightModulesObjIso`, used wherever the two meet, and
`twistedSequence` is reducible so that its component projections `.X₂`, `.f`, `.g` are too.

**Cohomology is the right derived global sections of `DCAG.Cohomology.AffineBase`**, the
functor [Stacks, Tag 089W] is stated at, and its long exact sequence is the `δ`-functor of
[Stacks, Tag 071H] obtained from
`DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives`, whose functors are that
right derived functor on the nose.  Using one cohomology functor for both halves is what lets
the connecting morphism of the long exact sequence be transported across the Tag 089W
comparison rather than merely compared with it.

## References

* [Stacks Project, Tag 0EGK](https://stacks.math.columbia.edu/tag/0EGK)
* [Stacks Project, Tag 089Z](https://stacks.math.columbia.edu/tag/089Z)
* [Stacks Project, Tag 08A0](https://stacks.math.columbia.edu/tag/08A0)
* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
* [Stacks Project, Tag 089W](https://stacks.math.columbia.edu/tag/089W)
* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.RelativeVeryAmple
open DCAG.AlgebraicGeometry.ProjTwistTensorPow
open DCAG.Cohomology.AffineBase
open DCAG.Cohomology.FormalFunctions (cohomologyDeltaFunctor
  cohomologyDeltaFunctor_functor)
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.HyperplaneTwistSequence

attribute [local instance] HasDerivedCategory.standard

/-! ### Tensoring on the right by an invertible module -/

/-- Tensoring an `𝒪_X`-module on the right by `M`, as an endofunctor of `X.Modules`.  This is
`DCAG.SheafOfModules.TensorPower.tensorRightFunctor` with the sheaf condition on the structure
presheaf of rings of the scheme supplied; on objects it is
`DCAG.RelativeVeryAmple.tensorModules X · M`. -/
abbrev tensorRightModules (X : Scheme.{u}) (M : X.Modules) : X.Modules ⥤ X.Modules :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, u, u, u}
      ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
        (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X)⟩).flip.obj M)

/-- Tensoring on the right by an invertible module preserves zero morphisms: it is an
equivalence, hence a left adjoint. -/
instance tensorRightModules_preservesZeroMorphisms (X : Scheme.{u}) (M : X.Modules)
    [IsInvertibleModule X M] : (tensorRightModules X M).PreservesZeroMorphisms :=
  haveI : (tensorRightModules X M).IsEquivalence :=
    DCAG.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X M
  haveI : (tensorRightModules X M).IsLeftAdjoint :=
    ((tensorRightModules X M).asEquivalence.toAdjunction).isLeftAdjoint
  inferInstance

/-- Tensoring on the right by an invertible module preserves finite limits: it is an
equivalence, hence a right adjoint. -/
instance tensorRightModules_preservesFiniteLimits (X : Scheme.{u}) (M : X.Modules)
    [IsInvertibleModule X M] : PreservesFiniteLimits (tensorRightModules X M) :=
  haveI : (tensorRightModules X M).IsEquivalence :=
    DCAG.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X M
  haveI : (tensorRightModules X M).IsRightAdjoint :=
    ((tensorRightModules X M).asEquivalence.symm.toAdjunction).isRightAdjoint
  inferInstance

/-- Tensoring on the right by an invertible module preserves finite colimits: it is an
equivalence, hence a left adjoint. -/
instance tensorRightModules_preservesFiniteColimits (X : Scheme.{u}) (M : X.Modules)
    [IsInvertibleModule X M] : PreservesFiniteColimits (tensorRightModules X M) :=
  haveI : (tensorRightModules X M).IsEquivalence :=
    DCAG.RelativeVeryAmple.isEquivalence_tensorRightFunctor_of_isInvertibleModule X M
  haveI : (tensorRightModules X M).IsLeftAdjoint :=
    ((tensorRightModules X M).asEquivalence.toAdjunction).isLeftAdjoint
  inferInstance

/-- **[Stacks, Tag 0B8L]** at the `AlgebraicGeometry.Scheme.Modules.pullback` spelling: the
pullback of an invertible `𝒪_S`-module along a morphism of schemes is invertible.  This is
`DCAG.InvertiblePullback.isInvertibleModule_pullback`, whose statement uses the definitionally
equal `RingedSpaceModuleAdjunction.modulePullback`; instance search does not unfold
`AlgebraicGeometry.Scheme.Modules.pullback` to reach it. -/
instance isInvertibleModule_schemeModulesPullback {X S : Scheme.{u}} (f : X ⟶ S) (M : S.Modules)
    [IsInvertibleModule S M] : IsInvertibleModule X ((Scheme.Modules.pullback f).obj M) :=
  DCAG.InvertiblePullback.isInvertibleModule_pullback f M

end DCAG.AlgebraicGeometry.HyperplaneTwistSequence

end
