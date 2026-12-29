/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/PicardSequenceLeftExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Topology.Sheaves.LocallySurjective
public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
public import Preliminaries.CohomologyOfSheaves.Torsors.GeneratorsOfARankOneModule
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.Sheaves.Forget
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.PicardFunctor

/-!
# Left exactness of the Picard sequence of a morphism with invariant structure sheaf

Let `f : X' ⟶ X` be a morphism of schemes whose comparison map `𝒪_X ⟶ f_*𝒪_{X'}` is an
isomorphism. Then pullback of Picard classes along `f` is injective: an invertible
`𝒪_X`-module whose pullback is trivial was already trivial.

For a morphism `f : X ⟶ S` of a big fppf site all of whose base-change projections
`X_T ⟶ T` have this property, that injectivity is exactness at `Pic(T)` of

`0 ⟶ Pic(T) ⟶ Pic(X_T) ⟶ Pic_{X/S}(T)`,

the first arrow being pullback along `X_T ⟶ T` and the second the canonical map to the Picard
functor.

## Implementation notes

The argument is cohomological rather than through the pushforward of modules. Under the
identification of `Pic(Y)` with `H¹(Y, 𝒪_Y^*)` of Tag 09NU, pullback of Picard classes is the
map induced by `𝒪_X^* ⟶ f_*𝒪_{X'}^*` followed by the first Leray edge map
`H¹(X, f_*𝒪_{X'}^*) ⟶ H¹(X', 𝒪_{X'}^*)`. The edge map is injective with no hypothesis, and the
first map is an isomorphism once `𝒪_X ⟶ f_*𝒪_{X'}` is, the units of a sheaf of rings being a
functor of it. The source argues instead that the unit `𝒩 ⟶ f_*f^*𝒩` is locally an
isomorphism, which needs the projection formula for an invertible module along an arbitrary
morphism; the cohomological route needs only functoriality.

## What is proved elsewhere

Exactness at `Pic(X_T)`, that a Picard class of `X_T` dying in `Pic_{X/S}(T)` is pulled back
from `T`, is not proved here: no declaration below states it. It is
`DCAG.PicardFunctor.exact_schemePullbackClass_baseChangeProj_toPicardFunctorHom_of_isIso_c`
in `StacksFrontier/AlgebraicGeometry/PicardScheme/PicardSequenceMiddleExactness.lean`, which
follows the source — building a module on `T` from the transition morphisms of a trivialisation
over an fppf covering, using the hypothesis on structure sheaves to read a comparison on
`X_{T_i ×_T T_j}` as one on `T_i ×_T T_j` — and discharges the descent step with
`AlgebraicGeometry.QuasicoherentDescentData.isEffective_fpqcPrecoverage`, the unconditional
effectivity half of Tag 023T.

## References

* [Stacks Project, Tag 0B9M](https://stacks.math.columbia.edu/tag/0B9M)
* [Stacks Project, Tag 0B9L](https://stacks.math.columbia.edu/tag/0B9L)
* [Stacks Project, Tag 09NU](https://stacks.math.columbia.edu/tag/09NU)
* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.PicardFunctor

variable (B : BigFppfSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S)
  (f : B.obj hX ⟶ B.obj hS)

/-- The projection `X_T ⟶ T` from the base change of `X ⟶ S` along a test scheme `T`. -/
abbrev baseChangeProj (T : BigFppfOver B S hS) :
    baseChange B hX hS f T ⟶ (BigFppfOver.toScheme B S hS).obj T :=
  pullback.snd (B.inclusion.map f) (B.inclusion.map T.hom)

end DCAG.PicardFunctor

end
