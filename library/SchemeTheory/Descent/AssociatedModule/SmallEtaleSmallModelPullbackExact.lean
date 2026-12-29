/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleSmallModelPullbackExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedToposHom
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorComparison
public import SchemeTheory.Descent.AssociatedModule.SmallEtalePullbackExact
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleExactAssociatedModule
public import Preliminaries.ModulesOnSites.RingedToposModulesPullbackToposGeneral

/-!
# Stacks 08H8 for `ε` read on the `Type u`-presented model

Let `S` be a scheme and let `ε : S_étale ⟶ S_Zar` be the comparison morphism of ringed topoi of
Stacks 08H7.  Stacks 08H8 asserts that the pullback `ε^*` of sheaves of modules is exact and
that it detects the zero sheaf.  Both are proved on the *small étale site* —
`AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule` and
`AlgebraicGeometry.SmallEtale.isZero_of_isZero_toZariskiModulePullback` — and this module
carries them across to `AlgebraicGeometry.SmallEtale.toZariskiSmallModelHom`, which is `ε` read
on the `Type u`-presented model of the small étale ringed topos, and to its
`AlgebraicGeometry.RingedToposSiteHom.pullbackTopos`.  That is the shape in which the
Stacks 06YY / 08H5 chain, and so the converse direction of Stacks 08HF, consumes them.

The transport is a single factorization, and nothing in it is new mathematics:

`ε_model^* ≅ ε^* ⋙ (transport to the model)`,

the second factor being an *equivalence* of categories of sheaves of modules.

## Main definitions

* `AlgebraicGeometry.SmallEtale.assocIso`: `ε^*` as the pullback of the modules development is
  the associated-module functor of Stacks 03DU (4).

## Main results

* `AlgebraicGeometry.SmallEtale.isZero_of_isZero_associatedModule_general`: the zero-detection
  assertion of Stacks 08H8 at the associated-module spelling of `ε^*`.

## Implementation notes

**The factorization is obtained from the direct images, not the inverse images.**  The pullback
of sheaves of modules is an abstract left adjoint, so there is nothing to compare on it
directly; what is compared is the *pushforward*, where everything is restriction of sections.
`AlgebraicGeometry.SmallEtale.toZariskiSmallModelHom` is by definition
`(toZariskiRingedToposHom).comp (toEtaleHom)`, so `CategoryTheory.SheafOfModules.pushforwardComp`
splits `ε_model_*` as `(toEtaleHom)_* ⋙ ε_*` with no hypothesis at all; `(toEtaleHom)_*` is the
inverse of `modelModulesEquiv`; and `ε_*` has `ε^*` as a left adjoint at the independent
universes the small étale site needs
(`AlgebraicGeometry.RingedToposSiteHom.pullbackPushforwardAdjunctionToposGeneral`, identified
with the associated-module functor by
`AlgebraicGeometry.SmallEtale.pullbackToposGeneral_toZariskiRingedToposHom`).  Uniqueness of
left adjoints does the rest.

**Why `restrictEquivalence` is stated for a bare equivalence of sites.**  Mathlib's
`CategoryTheory.SheafOfModules.pushforwardPushforwardEquivalence` asks for two structure maps and
two compatibilities; for restriction along an equivalence the structure map in one direction is
the identity and in the other the counit, and then both compatibilities are the triangle
identities.  Stated at a variable equivalence, the two proofs are three lines; stated at the
comparison of the small étale site with its model they are not, because the projections of the
two ringed topoi do not reduce at the transparency `simp` and `rw` work at.  The hypotheses are
discharged at the comparison by `rfl`, which is what
`AlgebraicGeometry.SmallEtale.modelModulesEquiv_functor` and `modelModulesEquiv_inverse` record.

**The two continuity instances are restated.**  `CategoryTheory.Functor.IsContinuous` of the
comparison is demanded at the `(ringedTopos B S hS).J`, `(smallModelRingedTopos B S hS).J` and
`(smallModelEquiv B S hS).symm.functor` spellings, none of which reduces at instance
transparency; the four `instance`s below are those restatements and nothing more.

**No `@[stacks 08H8]` attribute is claimed.**  The tag's four assertions are registered on the
small étale site, at
`AlgebraicGeometry.SmallEtale.isFlatMapULift_inverseImageStructureMap`,
`AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule`,
`AlgebraicGeometry.SmallEtale.isZero_of_isZero_toZariskiModulePullback` and
`AlgebraicGeometry.SmallEtale.isRightAdjoint_toZariskiModulePushforward`; what is here is their
transport to a second presentation of the same morphism, so a tag would double-count.

## References

* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
* [Stacks Project, Tag 08H7](https://stacks.math.columbia.edu/tag/08H7)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry.SmallEtale

universe u

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### `ε^*` on the small étale site, at the two spellings -/

/-- **`ε^*` of the modules development is the associated-module functor.**  Both are left
adjoints of the direct image along `ε`; this is
`AlgebraicGeometry.RingedSite.HomGeneral.pullbackModulesToposIsoGeneral` read at `ε`, exactly as
`AlgebraicGeometry.SmallEtale.preservesFiniteLimits_associatedModule` reads it. -/
public def assocIso : toZariskiModulePullback B S hS ≅ associatedModule B S hS :=
  RingedSite.HomGeneral.pullbackModulesToposIsoGeneral (toZariskiRingedSiteHom B S hS)

/-- **The zero-detection assertion of Stacks 08H8, at the associated-module spelling of `ε^*`.**
If `𝓕^a = 0` then `𝓕 = 0`, for an arbitrary sheaf of `𝒪_S`-modules `𝓕`.

This is
`AlgebraicGeometry.SmallEtale.isZero_of_isZero_toZariskiModulePullback` read through
`AlgebraicGeometry.SmallEtale.assocIso`. -/
public theorem isZero_of_isZero_associatedModule_general
    (F : _root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedTopos.O))
    (h : IsZero ((associatedModule B S hS).obj F)) : IsZero F :=
  isZero_of_isZero_toZariskiModulePullback B S hS F (h.of_iso ((assocIso B S hS).app F))

end AlgebraicGeometry.SmallEtale

end
