/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictPseudoCoherentPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPushforwardRelative
public import Preliminaries.CohomologyOfSheaves.RestrictPseudoCoherent

/-!
# Pseudo-coherence and the derived pullback along the inclusion of an open subspace

Restriction of `𝒪_X`-modules to an open subspace of a ringed space appears in this development
under two names: `AlgebraicGeometry.RingedSpace.restrictModules`, the pushforward along the
functor `U.isOpenEmbedding.functor` on opens, in which pseudo-coherence is phrased, and
`DCAG.Cohomology.HigherDirectImage.moduleRestriction`, in which the derived pullback of
Tag 079W is phrased. This file identifies the two functors they induce on derived categories and
transports `m`-pseudo-coherence and pseudo-coherence across that identification, so that the two
preservation statements become available in the `derivedPullback` spelling.

## Main definitions

* `AlgebraicGeometry.RingedSpace.derivedRestrictModulesIsoDerivedPullback`: the identification
  `(·)|_W ≅ Lj_W^*` of derived restriction to an open subspace with the derived pullback along
  its inclusion.
* `AlgebraicGeometry.Scheme.Modules.derivedRestrictModulesIsoDerivedPullback`: the same for an
  open subscheme, in the spelling `derivedPullback W.ι.toLRSHom.toShHom`.

## Implementation notes

Both halves of the crossing are definitional identifications, not merely equivalences.
`DCAG.StrictlyPerfect.structureSheafOfRings X` and
`structureSheafRing X` are two constructions of the structure sheaf of `X`
with commutativity forgotten, and they are equal by definition, as are the two spellings of the
structure sheaf of an open subspace; `AlgebraicGeometry.RingedSpace.restrictModules X W` and
`DCAG.Cohomology.HigherDirectImage.moduleRestriction X W` are then one and the same
`CategoryTheory.SheafOfModules.pushforward` along `W.isOpenEmbedding.functor` with identity
change of rings, and the functors they induce on derived categories agree on the nose as well.
The identification is therefore `DCAG.Cohomology.DerivedOpenImmersion`'s comparison of the
derived pullback with `moduleRestriction`, read at the other spelling; nothing is transported
along an equivalence of categories.

Because the two spellings are definitionally but not reducibly equal, the crossings are paid
where a conversion check runs at default transparency: in the statement of the identification,
whose left-hand side fixes the `structureSheafOfRings` spelling, and in the term-mode
applications of `AlgebraicGeometry.RingedSpace.IsPseudoCoherentFrom.of_iso`. Instance synthesis
does not cross between the spellings, so each pseudo-coherence statement is proved in the
`restrictModules` spelling first and crossed once, at the end.

The unbounded predicate asks for a *single* complex that is `m`-pseudo-coherent for every `m`,
so it is not the conjunction over `m` of the bounded one; the complex produced by
`AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_restrictComplex` is independent of
`m`, which is what makes the unbounded statement available.

Everything is stated at `CategoryTheory.HasDerivedCategory.standard`, the model in which the
derived pullback and its coherences are built.

## References

* [Stacks Project, Definition 36.60.1 (Tag 08CB)](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Lemma 20.28.6 (Tag 079W)](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Lemma 36.60.9 (Tag 09VA)](https://stacks.math.columbia.edu/tag/09VA)
* [Stacks Project, Lemma 35.9.1 (Tag 0DI7)](https://stacks.math.columbia.edu/tag/0DI7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open scoped AlgebraicGeometry

universe d u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSpace

/-! ### The two vocabularies of derived restriction to an open subspace -/

/-- **Derived restriction to an open subspace is the derived pullback along its inclusion.**
`(·)|_W ≅ Lj_W^*` as functors `D(𝒪_X) ⥤ D(𝒪_{X|W})`, for `W` an open of a ringed space `X`. -/
public def derivedRestrictModulesIsoDerivedPullback (X : RingedSpace.{u, u})
    (W : Opens X.carrier) :
    derivedRestrictModules X W ≅ derivedPullback (X.ofRestrict W.isOpenEmbedding) :=
  (DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackModuleRestrictionIso X W).symm

end AlgebraicGeometry.RingedSpace

end
