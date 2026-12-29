/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NumericalIntersection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Choose.Sum
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Polynomial.Numerical
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import Mathlib.Algebra.BigOperators.Finprod
public import SchemeTheory.Varieties.EulerCharAdditivity.TwoOutOfThree
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FormalAlgebraization
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.CohomologyOverBaseUniverseLift
public import Preliminaries.ModulesOnSites.Sheaf.FreeSectionsTuples
public import Preliminaries.ModulesOnSites.Sheaf.UliftForPresentationSmallSections
public import Preliminaries.ModulesOnSites.Sheaf.UniverseLift
public import Preliminaries.ModulesOnSites.Stacks.Quasicoherent.SectionUniverseLiftDescent
public import Preliminaries.CohomologyOnSites.Topologies.CoherentSectionUniverseLift
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.Logic.Small.Set
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperModuleCohomologyFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentCohomologyUniformVanishing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedAffineBase
public import SchemeTheory.TopologiesOnSchemes.BaseIdealMultiple
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Coherence
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.UliftTensorPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorEncodings
public import Preliminaries.SheavesOfModules.Ample.AmpleCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandSheafify
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentQuasicoherence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteLocallyFreeCoherent
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import Preliminaries.Topology.Noetherian.Image
public import Preliminaries.Topology.Noetherian.QuasiCompactLocally
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite

/-!
# Numerical intersection numbers on a proper algebraic space over a field

Let `k` be a field, let `X` be a proper algebraic space over `k`, let `i : Z ⟶ X` be a closed
subspace of dimension `d` and let `L₁, …, L_d` be invertible `𝒪_X`-modules.  The intersection
number `(L₁ ⋯ L_d · Z)` is the coefficient of `n₁ ⋯ n_d` in the numerical polynomial

`χ(X, i_*𝒪_Z ⊗ L₁^{⊗ n₁} ⊗ ⋯ ⊗ L_d^{⊗ n_d})`.

The coefficient of the squarefree monomial `n₁ ⋯ n_d` in a polynomial of total degree at most
`d` is the `d`-fold mixed finite difference `∑_{S ⊆ {1, …, d}} (-1)^{d - |S|} P(1_S)` of its
values at the indicator functions `1_S`, so the intersection number is *defined* here by that
alternating sum of Euler characteristics.  It is therefore an honest integer, with no choice of
data from an existence statement and no appeal to polynomiality, and the source's own
description is recovered as a theorem.

## Main results

The twist `M ⊗ L₁^{⊗ n₁} ⊗ ⋯ ⊗ L_d^{⊗ n_d}` itself — `AlgebraicGeometry.Space.twistStep`,
`AlgebraicGeometry.Space.twistedModule` and `AlgebraicGeometry.Space.twistedModuleUlift` — the
direct image `AlgebraicGeometry.Space.structureSheafPushforward` of the structure sheaf along a
morphism, and the coherence of the twists of that direct image are in
`StacksFrontier/AlgebraicGeometry/Spaces/TwistedModuleCoherent.lean`.

## Implementation notes

**Why the finite difference is the definition.**  Evaluating a monomial `n^a` at the indicator
function of `S ⊆ {1, …, d}` gives `1` precisely when the support of `a` is contained in `S`, and
`0` in every other case, so the alternating sum `∑_S (-1)^{d - |S|} P(1_S)` is the sum of the
coefficients
of the `a` whose support is all of `Fin d`; a total degree of at most `d` forces such an `a` to
be `(1, …, 1)`.  The resulting formula involves only finitely many values of the function, so it
makes sense before polynomiality is known, and it is manifestly integral, which is why the
intersection number is `ℤ`-valued here rather than `ℚ`-valued.  That monomial computation is
pure algebra and is `MvPolynomial.sum_neg_one_pow_mul_eval_indicator_eq_coeff_one` of
`library/Preliminaries/CommutativeAlgebra/Polynomial/Numerical.lean`, where the scheme-level
intersection number of
Stacks 0BEP reads it as well.

**What additivity carries, and why.**  The source proves Stacks 0EDH by applying Stacks 0DN4 to
the `d + 1` invertible modules obtained from `L₁, …, L_d` by replacing `L_{i₀}` by the pair
`L_{i₀}'', L_{i₀}'`, and reading the three intersection numbers off the resulting numerical
polynomial.  That polynomial — the numerical polynomial of **Stacks 0DN4** for the split family,
of total degree at most `d` in `d + 1` variables — is proved in
`StacksFrontier/AlgebraicGeometry/Spaces/IntersectionNumberPolynomial.lean`, which imports this
file, so here it is the hypothesis `Q` of
`AlgebraicGeometry.Space.intersectionNumber_eq_add_of_iso_tensorSheaf`, discharged in
`StacksFrontier/AlgebraicGeometry/Spaces/IntersectionNumberAdditivity.lean`.  This is the
hypothesis `P` of the neighbouring `intersectionNumber_eq_coeff` and of
`AlgebraicGeometry.Space.intersectionNumber_eq_intersectionNumber_of_isEffectiveCartierDivisor`
one family larger, and it is used here exactly as it is used there.

Nothing else is carried.  The three comparisons between the twists by the split family and the
twists by `L`, by `L'` and by `L''` are **proved**, and this is where most of the work of the
file goes.  Only two exponents ever occur, because the intersection number is the mixed finite
difference at the indicator tuples: the comparisons are needed at exponent `1` and at exponent
`0`, so neither the multiplication of tensor powers nor its coherence (Stacks 01CU) is needed,
only

* `DCAG.SheafOfModules.Invertible.tensorProductRightUnitor`, since `L^{⊗ 0}` is the structure
  sheaf by `DCAG.SheafOfModules.Invertible.tensorPower_zero`, which makes a twisting step at
  exponent `0` the identity (`AlgebraicGeometry.Space.twistStepZeroIso`);
* `DCAG.SheafOfModules.Invertible.tensorProductAssociator` and `tensorPowerOneIso`, which turn
  a twist by `L_{i₀} ≅ L_{i₀}' ⊗ L_{i₀}''` at exponent `1` into the two successive twists by
  `L_{i₀}'` and `L_{i₀}''` (`AlgebraicGeometry.Space.twistStepOneTensorIso`);
* `DCAG.SheafOfModules.Invertible.tensorProductBraiding`, which commutes two twisting steps
  (`AlgebraicGeometry.Space.twistStepSwapIso`) and so moves the new factor from the front of the
  chain to the index `i₀`;
* `AlgebraicGeometry.Space.eulerCharacteristic_congr`, the invariance of the Euler
  characteristic under an isomorphism of its module.

The bookkeeping that assembles these is the splitting of the chain of twisting steps at the index
`i₀` — the list of indices is `List.take` of it, then `i₀`, then `List.drop` — and the two facts
that the step function only depends on the modules and exponents at the indices it visits and
that the chain preserves isomorphisms of the module it starts from.

**The dimension hypothesis.**  `AlgebraicGeometry.Space.dimension … Z = d` is carried on the
definition itself, as is the closed-immersion hypothesis on `i`; both type-check there and
neither is used in the body, which is a finite sum of Euler characteristics for every family of
`d` invertible modules.  They are the source's hypotheses and are kept so that the entity
defined is the one of the tag; the number assigned to data not satisfying them is of no
interest.

**The module universes.**  `AlgebraicGeometry.Space.eulerCharacteristic` takes its module in
`AlgebraicGeometry.Space.Modules.{u, max (u + 1) w}`, because the derived global sections of a
ringed site take values in a module universe containing the site.  The direct image of modules
along a morphism of algebraic spaces and the tensor product and tensor powers of sheaves of
modules are all available only at `AlgebraicGeometry.Space.Modules.{u, u}`, the sheafification
instances of the small étale ringed site being available for `AddCommGrpCat.{u}`.  All of the
module algebra is therefore performed at `Modules.{u, u}` and the universe of the sections is
raised exactly once, by `SheafOfModules.uliftForPresentation`, immediately before the Euler
characteristic is taken.

**Invertibility and coherence.**  Invertibility is `DCAG.SheafOfModules.IsInvertible`, which
is the spelling the small étale ringed site already uses in
`StacksFrontier.AlgebraicGeometry.Spaces.InvertibleCoherent`.

Coherence of the twists is **not** a hypothesis: the Euler characteristic of Stacks 0DN1 takes
coherence of its module as an instance, and here that instance is *discharged*, by
`AlgebraicGeometry.Space.isCoherent_twistedModuleUlift_structureSheafPushforward` of
`StacksFrontier/AlgebraicGeometry/Spaces/TwistedModuleCoherent.lean`.  Its three inputs are that a
proper algebraic space over a field is locally Noetherian (Stacks 04ZK), that the direct image
`i_*𝒪_Z` of the structure sheaf along a closed immersion is coherent
(`AlgebraicGeometry.Space.isCoherent_structureSheafPushforward`), and that the twist of a
coherent module by tensor powers of invertible modules is coherent (Stacks 07UB and 03L6).  So
`AlgebraicGeometry.Space.intersectionNumber` and
`AlgebraicGeometry.Space.selfIntersectionNumber` carry exactly the hypotheses of the source
statement and nothing else, and the same is true of
`AlgebraicGeometry.Space.intersectionNumber_eq_sum` and of
`AlgebraicGeometry.Space.intersectionNumber_eq_coeff`, whose statements name the discharged
instance explicitly rather than quantifying over it.

## References

* [Stacks Project, Tag 0EDF](https://stacks.math.columbia.edu/tag/0EDF)
* [Stacks Project, Tag 0EDG](https://stacks.math.columbia.edu/tag/0EDG)
* [Stacks Project, Tag 0EDH](https://stacks.math.columbia.edu/tag/0EDH)
* [Stacks Project, Tag 0DN4](https://stacks.math.columbia.edu/tag/0DN4)
* [Stacks Project, Tag 0DN1](https://stacks.math.columbia.edu/tag/0DN1)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 04N6](https://stacks.math.columbia.edu/tag/04N6)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe u w

namespace AlgebraicGeometry.Space

/-! ### Twisting a module by integer powers of a family of invertible modules -/

section Twist

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- Prefixing an invertible module to a family of invertible modules: every member of
`Fin.cons N L` is invertible. -/
instance isInvertible_cons {d : ℕ} (N : Modules.{u, u} B S hS F hF)
    (L : Fin d → Modules.{u, u} B S hS F hF)
    [DCAG.SheafOfModules.IsInvertible (structurePresheaf B S hS F)
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).property N]
    [∀ j, DCAG.SheafOfModules.IsInvertible (structurePresheaf B S hS F)
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).property (L j)]
    (p : Fin (d + 1)) :
    DCAG.SheafOfModules.IsInvertible (structurePresheaf B S hS F)
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O).property
      ((Fin.cons N L : Fin (d + 1) → Modules.{u, u} B S hS F hF) p) := by
  induction p using Fin.cases with
  | zero => rw [Fin.cons_zero]; infer_instance
  | succ j => rw [Fin.cons_succ]; infer_instance

/-- Raising the universe of the sections preserves isomorphisms: the action of
`SheafOfModules.uliftForPresentation` on an isomorphism, built from
`SheafOfModules.uliftForPresentationMap` and its two functor laws. -/
def uliftForPresentationMapIso {A A' : Modules.{u, u} B S hS F hF} (e : A ≅ A') :
    SheafOfModules.uliftForPresentation.{u + 1, u, u, u, max (u + 1) w} A ≅
      SheafOfModules.uliftForPresentation.{u + 1, u, u, u, max (u + 1) w} A' where
  hom := SheafOfModules.uliftForPresentationMap.{u + 1, u, u, u, max (u + 1) w} e.hom
  inv := SheafOfModules.uliftForPresentationMap.{u + 1, u, u, u, max (u + 1) w} e.inv
  hom_inv_id := by
    rw [← SheafOfModules.uliftForPresentationMap_comp, e.hom_inv_id,
      SheafOfModules.uliftForPresentationMap_id]
  inv_hom_id := by
    rw [← SheafOfModules.uliftForPresentationMap_comp, e.inv_hom_id,
      SheafOfModules.uliftForPresentationMap_id]

end Twist

end AlgebraicGeometry.Space

end
