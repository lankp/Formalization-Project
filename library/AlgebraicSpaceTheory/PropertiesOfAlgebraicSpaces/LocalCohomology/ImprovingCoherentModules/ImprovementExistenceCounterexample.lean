/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LocalCohomology/ImprovingCoherentModules/ImprovementExistenceCounterexample.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import Preliminaries.SheavesOnSpaces.PresheafOfModules.StalkMap
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Examples.HironakaConicIntersection
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Topology.Sheaves.LocallySurjective
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Stalks
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Basic
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.PropertiesOfSchemes.Divisors.SupportedSections.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import SchemeTheory.PropertiesOfSchemes.SupportedSections
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.MorphismsOfSchemes.Scheme.QuasiCoherent.LargestSubsheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeLocallySurjective
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.SheavesOfModules.Colimits
public import Mathlib.Topology.Inseparable
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DepthCoheight
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
public import Preliminaries.CommutativeAlgebra.Depth.FlatLocalHom
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import SchemeTheory.Divisors.HartogsExtension.Basic
public import SchemeTheory.Divisors.PushforwardRegularity.Basic
public import SchemeTheory.PropertiesOfSchemes.StalkFiniteType.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ext.Baer
public import Mathlib.RingTheory.Depth.Rees
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import Preliminaries.Topology.Dimension.DimensionFunction
public import SchemeTheory.Divisors.EffectiveCartierStalk.VanishingIdealStalk
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.RestrictOpen
public import Mathlib.AlgebraicGeometry.Stalk
public import SchemeTheory.LocalCohomology.CoherentPushforwardCriteria.ClosedImmersionCoherence
public import SchemeTheory.LocalCohomology.LocalCohomology.CoherentPushforwardCriterion
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.PropertiesOfSchemes.Cohomology.Coherent.FiniteTilde
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Affine
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.FlatBaseChange.Descent
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Preliminaries.MoreOnAlgebra.Reflexive
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.Coherent
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.PropertiesOfSchemes.FiberRank.Basic
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.Divisors.Reflexive.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Support
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Shrink
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import Mathlib.Algebra.Homology.Embedding.Basic
public import SchemeTheory.LocalCohomology.LowDegree
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import SchemeTheory.MorphismsOfSchemes.FiniteType.UniversallyCatenary
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulay
public import SchemeTheory.PropertiesOfSchemes.SchemeTypesAndCatenary.Catenary
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Catenary
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.MoreOnAlgebra.Excellent.Basic
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import SchemeTheory.MorphismsOfSchemes.Support.Specialization
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Mathlib.AlgebraicGeometry.ResidueField
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.MoreOnAlgebra.Catenary.Formal
public import Preliminaries.CommutativeAlgebra.Depth.RingEquiv
public import Mathlib
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.Unramified.Field
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.LocusBaseChange
public import Preliminaries.MoreOnAlgebra.FormalFibres.RingMapProperty.QuasiFiniteFormalFibres
public import Preliminaries.MoreOnAlgebra.FormalFibres.RingMapProperty.QuotientCompletion
public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.Instances
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Algebra.Field.ULift
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientCompletionMap
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHomProperties
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Tactic
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.Defs
public import Preliminaries.CommutativeAlgebra.Kaehler.SmoothRingMapsInTheNoetherianCase
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Localization
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TFAE
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.FieldExtension
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.MoreOnAlgebra.AscentAlongRegularRingHom
public import Preliminaries.MoreOnAlgebra.RegularRingHom
public import Preliminaries.CommutativeAlgebra.Serre.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.Serre.FlatAscent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularRing
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
public import Mathlib.RingTheory.EssentialFiniteness
public import Preliminaries.MoreOnAlgebra.FormalFibres.Localization
public import Preliminaries.MoreOnAlgebra.GRing.Criteria
public import Preliminaries.MoreOnAlgebra.GRing.EssFiniteType
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.MoreOnAlgebra.GRing.Henselization
public import Preliminaries.CommutativeAlgebra.MvPolynomial.VariablesRegular
public import Preliminaries.CommutativeAlgebra.Depth.FlatFibreAssociatedPrime
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.MaximalCohenMacaulay
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The obstruction refuting the existence clause of [Stacks, Tag 0DX5]

The existence assertion of [Stacks, Tag 0DX5] — that every coherent module `F` on a Noetherian,
universally catenary scheme with `(S₁)` formal fibres admits a map `F → F''` which is an
isomorphism on stalks off a closed subset `Z`, surjective with target of depth one at the points
of `Z` reached by an immediate specialization from an associated point outside `Z`, and of depth
at least two at the remaining points of `Z` — is false. A counterexample is
`X = Spec k[u, v, w]`, `Z = V(u, v)` and `F = (u, v)~ ⊕ (k[u, v, w]/(u, w))~`; the prose argument
is recorded in the module
`StacksFrontier.AlgebraicGeometry.LocalCohomology.ImprovingCoherentModules.ImprovementExistence`,
and the sharp criterion under which the assertion *does* hold is
`AlgebraicGeometry.existsUnique_improvement_of_disjoint_closure_lowDepthNotReached`.

This module proves that refutation unconditionally: its ring-theoretic heart, then the statement
about `AlgebraicGeometry.IsImprovement` itself, and then the five facts about `k[u, v, w]` that
instantiate it. Write `𝔭 = (u, v)`, so that
`R = k[u, v, w]_𝔭` is a two-dimensional regular local ring and `F_𝔭` is its maximal ideal `𝔪`
(the second summand dies at `𝔭` because `w ∉ 𝔭`). Condition (2) of the source at the closed point
`(u, v, w)` localizes to a surjection `𝔪 ↠ F''_𝔭`, while condition (3) at `𝔭`, which is *not*
reached from outside `Z`, demands `depth F''_𝔭 ≥ 2 = dim R`. The two are incompatible:

* a module of depth `dim R` over a regular local ring is free ([Stacks, Tag 00NT], available here
  as `regular_mcm_free`), and
* the maximal ideal of a regular local ring of dimension at least two admits no surjection onto a
  nonzero free module, because such a surjection splits the inclusion `𝔪 ⊆ R` and a split ideal is
  principal, whereas `𝔪` needs `dim R` generators.

The same obstruction can be read off the depth alone: `depth_𝔪(𝔪) = 1` whenever `R` has positive
depth, so `𝔪` itself already violates condition (3) at `𝔭`.

## Main results

The five facts instantiating the scheme-level statement at `k[u, v, w]` are

The ring theory of `k[u, v, w]` these rest on is

* `DCAG.ImprovementCounterexample.height_span_image_X`: the height of the ideal generated by a
  finite set of variables of a polynomial ring over a Noetherian domain is the size of that set.
  Primality of that ideal is `DCAG.Examples.HironakaConicIntersection.isPrime_span_image_X`.

## Implementation notes

The splitting argument is the one-line identity `b = a · f(b)` for `b` in an ideal `I` carrying
`f : I →ₗ[R] R` with `f(a) = 1`, valid because `b • a = a • b` inside `I`; no domain hypothesis and
no choice of a complement are needed. Non-principality of `𝔪` is read off the definition of
`IsRegularLocalRing`, through `IsLocalRing.finrank_cotangentSpace_le_one_iff` and
`IsRegularLocalRing.iff_finrank_cotangentSpace`.

`depth_𝔪(𝔪) = 1` is the second and third inequalities of [Stacks, Tag 00LX]
(`Module.min_depth_le_depth_of_exact`) applied to `0 → 𝔪 → R → R/𝔪 → 0`, together with
`depth_𝔪(R/𝔪) = 0`, which is `Module.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes` and
`associatedPrimes.eq_singleton_of_isPrimary`.

Freeness of a depth-two module is `regular_mcm_free`, whose maximal Cohen–Macaulay hypothesis is
phrased by a regular sequence of length `dim R`; the sequence is produced from the depth by part
(2) of [Stacks, Tag 090R], `Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append`,
started at the empty sequence.

**Transporting condition (2) down to a generalization.** The conditions of
`AlgebraicGeometry.IsImprovement` are stated on `TopCat.Presheaf.stalkFunctor Ab`, and Mathlib's
`TopCat.Presheaf.stalkSpecializes_stalkFunctor_map` is the naturality square for exactly that
functor against the comparison of stalks at a specialization. Together with
`DCAG.ModuleStalkSpecialization.isLocalizedModule_atPrime_stalkSpecializes`, which exhibits the
stalk at a generalization as a localization, it turns surjectivity at a point into surjectivity at
every generalization: divide a preimage by the scalar that the localization produces, which is a
unit in the local ring at the generalization. Mathlib's `⤳` has the generalization on the left, so
the specialization used here is `𝔭 ⤳ (u, v, w)`.

**Two spellings of the module structure on a stalk.** `AlgebraicGeometry.IsImprovement` states its
depth conditions against `PresheafOfModules.instModuleCarrier…`, the Mathlib instance on
`TopCat.Presheaf.stalk F.val.presheaf x`, while the localization results are stated against
`DCAG.ModuleStalkSpecialization.stalkModule`, the same term read on
`AlgebraicGeometry.Scheme.Modules.presheaf`. The two are definitionally equal but neither
spelling's instance is found by search for the other, so the stalk map is assembled here as a
linear map in the second spelling, its semilinearity taken from
`DCAG.ModuleSkyscraper.modulesStalkFunctor` — the `ModuleCat`-valued stalk functor, whose action
on morphisms is `AlgebraicGeometry.stalkMapLinear` by `rfl`. That is the only crossing, and it is
the reason the `let`-bound linear maps appear in the two proofs below.

**Why nontriviality has to be imported from the generic point.** This library gives a vanishing
module depth `⊤`, so condition (3) holds at `𝔭` for a trivial reason as soon as `F''_𝔭 = 0`; a
statement of the refutation without a nonvanishing input is therefore false. The input used is
condition (1) at the generic point `(0) ∉ Z`, where the map is an isomorphism on stalks, carried to
`𝔭` by [Stacks, Tag 05AC] (`AlgebraicGeometry.Scheme.Modules.stableUnderSpecialization_supp`).

**The ideals generated by variables.** `(u)`, `(u, v)`, `(u, w)` and `(u, v, w)` are the ideals
`Ideal.span (MvPolynomial.X '' ↑s)` for `s : Finset (Fin 3)`. Primality is
`DCAG.Examples.HironakaConicIntersection.isPrime_span_image_X`, which reads it off the kernel
of the retraction killing the variables in `s`, and is not reproved here. The height is `s.card`:
at most by Krull's height theorem (`Ideal.height_le_card_of_mem_minimalPrimes_span`), and at
least by the chain of the initial segments of `s`, each inclusion strict because a variable
outside `s` is outside the ideal (`MvPolynomial.mem_ideal_span_X_image`).

That gives the covering `(u, w) ⋖ (u, v, w)` — a prime strictly between would have height at
least `2 + 1` and at most `3 - 1` — and hence the immediacy of that specialization through
`immediateSpec_iff_covby`, which reduces `IsImmediateSpecialization` on a prime spectrum to the
covering relation. Non-immediacy of `(0) ⤳ (u, v)` is the chain `(0) ⊊ (u) ⊊ (u, v)`.

**Points of `Spec R` versus primes of `R`.** Instance search cannot see a term of
`PrimeSpectrum R` as a point of the carrier of `Spec R` without unfolding `Spec`, so the stalk
statements are phrased with `DCAG.ImprovementCounterexample.cexPt`, the point named at the
scheme's own type, and the ideal statements with
`DCAG.ImprovementCounterexample.varPrime`. For the same reason the order on `PrimeSpectrum R`
and the specialization order on the carrier of `Spec R`, definitionally the same but two
distinct instances, are bridged by
`DCAG.ImprovementCounterexample.not_isImmediateSpecialization_of_lt_of_lt` and
`DCAG.ImprovementCounterexample.asIdeal_le_asIdeal_of_isImmediateSpecialization`.

**How `F_𝔭 ≅ 𝔪_𝔭` is obtained.** `AlgebraicGeometry.StructureSheaf.toStalkₗ` presents `F_𝔭` as
the localization of `(u, v) ⊕ k[u, v, w]/(u, w)` at `𝔭`,
`AlgebraicGeometry.StructureSheaf.IsLocalization.to_stalk` presents `𝒪_{X,𝔭}` as the
localization of `k[u, v, w]`, and `Submodule.toLocalized'` presents the localization of the ideal
`(u, v)` inside it, which is `𝔭 · 𝒪_{X,𝔭} = 𝔪_𝔭` by `IsLocalization.map_under`. The
projection killing the second summand is again a localization map because `w ∉ 𝔭` annihilates
`k[u, v, w]/(u, w)` (`DCAG.ImprovementCounterexample.isLocalizedModule_comp_fst`), so
`IsLocalizedModule.linearEquiv` identifies the two localizations, and the resulting
`k[u, v, w]`-linear isomorphism is automatically `𝒪_{X,𝔭}`-linear by
`LinearEquiv.extendScalarsOfIsLocalization`. The scalar tower that needs is `rfl`: the
`k[u, v, w]`-action on the stalk of `M~` is by definition the `𝒪_{X,𝔭}`-action along
`AlgebraicGeometry.StructureSheaf.toStalk`.

`Ass(F) = {(0), (u, w)}` is `associatedPrimes_prod_quotient_eq` carried to the sheaf by the
affine comparison of [Stacks, Tag 02OK], `DCAG.LocalCohomology.isAssociatedPoint_tilde_iff`,
with the two spellings of an associated prime reconciled by
`DCAG.Depth.isAssociatedPrimeStacks_iff_mem_associatedPrimes`.

Nothing here is tagged. These lemmas show that the existence clause of [Stacks, Tag 0DX5] fails
as stated. Its corrected form, at exactly the source's hypotheses, is registered in
`CorrectedImprovement.lean` of this directory as
`AlgebraicGeometry.exists_isImprovement_iff_two_le_depth_depthOneQuotient` (existence holds if and
only if the depth-one quotient has depth two at the points generalizing a reached point without
being one, which fails here at `(u, v)`) and
`AlgebraicGeometry.existsUnique_isCorrectedImprovement` (the conditions corrected at those points,
existence and uniqueness).

## Which of the source's hypotheses are witnessed here

The refutation theorem below is unconditional: it quantifies over all `G` and all `F ⟶ G` and
assumes nothing. What needs separate checking is the *other* direction — that `X`, `Z` and `F` are
a legitimate instance of [Stacks, Tag 0DX5], so that what is refuted is the source's assertion at
the source's own hypotheses. All five are machine-checked:

* **`F` coherent** — `DCAG.ImprovementCounterexample.isCoherent_cexSheaf`.
* **`Z` closed** — `DCAG.ImprovementCounterexample.isClosed_cexZ`.
* **`X` Noetherian** — `IsNoetherian (cexScheme k)`, by instance search.
* **`X` universally catenary** —
  `DCAG.ImprovementCounterexample.isUniversallyCatenary_cexScheme`.
* **the local rings of `X` have `(S₁)` formal fibres** —
  `DCAG.ImprovementCounterexample.hasSerreCondition_one_formalFibres_cexScheme`, stated in the
  shape every consumer in this library takes it, the `hFibres` binder of the sharp true form
  `AlgebraicGeometry.existsUnique_improvement_of_disjoint_closure_lowDepthNotReached` among them.

Both of the last two come from one input, `DCAG.ImprovementCounterexample.isExcellent_cexRing`:
`k[u, v, w]` is a finite-type algebra over a field, hence excellent ([Stacks, Tag 07QW]), and an
excellent ring is universally catenary and a G-ring. Universal catenarity of the *scheme* is then
`AlgebraicGeometry.Scheme.isUniversallyCatenary_spec`; `Spec` of a Noetherian universally
catenary ring is universally catenary, which is the affine case of [Stacks, Tag 02JB] part (1).

The `(S₁)` formal fibres run through `hasSerreCondition_one_formalFibres_of_isGRing_localization`,
added to `StacksFrontier.RingTheory.FormalFibres.SerreConditionOne` for this: being a G-ring is
geometric regularity of the formal fibres of each localization ([Stacks, Tag 07GH] through
`DCAG.GRing.formalFibersHaveAt_iff_isRegularRingHom`), a geometrically regular fibre is regular
when the test extension is the residue field itself, and a regular ring satisfies every `(Sₙ)`
(`HasSerreCondition.of_isRegularRing`). Before this, every result in that file merely
*propagated* the condition — along an essentially-finite-type map, along a surjection, through the
axioms of [Stacks, Tag 0BIV] — and nothing established it for a concrete ring.

No computation of `AlgebraicGeometry.Scheme.completedLocalRing` at a point of an affine scheme is
needed to cross from the ring statement to the scheme one. That constant is by definition the
adic completion of the stalk at its maximal ideal, so the scheme-level hypothesis *is* the
ring-level statement at the stalk; all that is required is the stalk's presentation as a
localization, which is Mathlib's `AlgebraicGeometry.Spec.stalkIso`, and the ring-level lemma takes
that isomorphism as an argument rather than demanding `IsGRing` of the stalk itself.

## The source's own proof, checked against this refutation

Two objections could rescue [Stacks, Tag 0DX5]'s existence clause, and both were checked against
the source text rather than against a paraphrase of it.

*Does clause (2) assert `depth = 1` or `depth ≥ 1`?*  The source asserts EQUALITY:
"is surjective and `depth(F''_x) = 1`", with the inequality appearing only in clause (3).
`AlgebraicGeometry.IsImprovement` matches this, with `= (1 : ℕ∞)` in clause (2) and
`(2 : ℕ∞) ≤ _` in clause (3).  The refutation is unaffected either way, because it consumes only
the surjectivity half of clause (2) and derives its contradiction from clause (3).

*Does the source derive 0DX5 from [Stacks, Tag 0EI3] or [Stacks, Tag 0EI4], perhaps with a subset
`T'` for which those lemmas' immediate-specialization hypotheses hold?*  No.  Neither tag is used
in the proof; 0EI3 appears on the page only as the next-lemma link and 0EI4 not at all.  The cited
inputs are Tags 0DX3, 0E9I, 0DWY, 0AWB, 0DX4 and 0338.  So there is no alternative choice of
subset that evades the counterexample.

The source's existence argument instead takes `Ass(F') = {x_1, …, x_n}`, lets `Z_{i,j}` be the
irreducible components of `Z ∩ Y_i` with `Y_i` the closure of `x_i`, and for those with
`d_{i,j} = 1` invokes Tag 0DWY for a neighbourhood `V_{i,j}` on which the depth is at least two at
the nearby points *of `Z_{i,j}`*; it then removes all of `Z ∩ V_{i,j}`.  That is precisely the step
this module refutes: the removal is blind to the generic points of the *other* components, and in
the counterexample `(u, v)` lies on a component with `d = 2`, is a generalization of the `d = 1`
point `(u, v, w)`, and so lies in every neighbourhood of it.

## References

* [Stacks Project, Tag 0DX5](https://stacks.math.columbia.edu/tag/0DX5)
* [Stacks Project, Tag 00NT](https://stacks.math.columbia.edu/tag/00NT)
* [Stacks Project, Tag 00LX](https://stacks.math.columbia.edu/tag/00LX)
* [Stacks Project, Tag 090R](https://stacks.math.columbia.edu/tag/090R)
* [Stacks Project, Tag 05AC](https://stacks.math.columbia.edu/tag/05AC)
* [Stacks Project, Tag 02OK](https://stacks.math.columbia.edu/tag/02OK)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 02JB](https://stacks.math.columbia.edu/tag/02JB)
* [Stacks Project, Tag 0BIV](https://stacks.math.columbia.edu/tag/0BIV)
* [Stacks Project, Tag 07GH](https://stacks.math.columbia.edu/tag/07GH)
* [Stacks Project, Tag 07QW](https://stacks.math.columbia.edu/tag/07QW)
-/

@[expose] public section

open CategoryTheory IsLocalRing TopologicalSpace
open AlgebraicGeometry DCAG.ModuleStalkSpecialization
open scoped TensorProduct

universe u

namespace DCAG.ImprovementCounterexample

/-! ### The ideals generated by variables in a polynomial ring -/

section Variables

variable {σ K : Type*} [CommRing K]

open MvPolynomial in
/-- A variable outside `s` does not lie in the ideal generated by the variables in `s`: it is a
nonzerodivisor modulo that ideal, which is proper. -/
theorem X_notMem_span_image_X [Nontrivial K] {s : Finset σ} {i : σ} (hi : i ∉ s) :
    (X i : MvPolynomial σ K) ∉ Ideal.span (X '' (s : Set σ)) := fun h =>
  MvPolynomial.one_notMem_span_X_image
    (MvPolynomial.mem_span_X_image_of_X_mul_mem (fun hc => hi (Finset.mem_coe.mp hc))
      (by simpa using h))

open MvPolynomial in
/-- The ideal generated by the variables in `s` is strictly smaller than the one generated by the
variables in `t` as soon as `s ⊆ t` and some index of `t` is missing from `s`. -/
theorem span_image_X_lt [Nontrivial K] {s t : Finset σ} (hst : s ⊆ t) {i : σ}
    (hit : i ∈ t) (his : i ∉ s) :
    (Ideal.span (X '' (s : Set σ) : Set (MvPolynomial σ K)))
      < Ideal.span (X '' (t : Set σ)) :=
  lt_of_le_of_ne (Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr hst))) fun hEq =>
    X_notMem_span_image_X his (hEq ▸ Ideal.subset_span (Set.mem_image_of_mem _ hit))

open MvPolynomial in
/-- The height of the ideal generated by `s.card` variables is at least `s.card`: the ideals
generated by the initial segments of `s` form a strictly increasing chain of primes. -/
theorem card_le_height_span_image_X [IsDomain K] (s : Finset σ) :
    (s.card : ℕ∞)
      ≤ (Ideal.span (X '' (s : Set σ) : Set (MvPolynomial σ K))).height := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i t hi ih =>
      have := DCAG.Examples.HironakaConicIntersection.isPrime_span_image_X (k := K) t
      have := DCAG.Examples.HironakaConicIntersection.isPrime_span_image_X (k := K)
        (insert i t)
      have hlt := Ideal.height_add_one_le_of_lt_of_isPrime
        (span_image_X_lt (K := K) (σ := σ) (Finset.subset_insert i t)
          (Finset.mem_insert_self i t) hi)
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact le_trans (add_le_add ih (le_refl (1 : ℕ∞))) hlt

open MvPolynomial in
/-- The height of the ideal generated by `s.card` variables is at most `s.card`: it is a prime
generated by `s.card` elements, so Krull's height theorem applies. -/
theorem height_span_image_X_le [IsDomain K] [IsNoetherianRing (MvPolynomial σ K)]
    (s : Finset σ) :
    (Ideal.span (X '' (s : Set σ) : Set (MvPolynomial σ K))).height ≤ s.card := by
  classical
  have := DCAG.Examples.HironakaConicIntersection.isPrime_span_image_X (k := K) s
  have hmem : Ideal.span (X '' (s : Set σ) : Set (MvPolynomial σ K)) ∈
      (Ideal.span (X '' (s : Set σ) : Set (MvPolynomial σ K))).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_subsingleton_self]
    exact rfl
  have h := Ideal.height_le_ncard_of_mem_minimalPrimes_span
    ((s : Set σ).toFinite.image _) hmem
  rwa [Set.ncard_image_of_injective _ MvPolynomial.X_injective,
    Set.ncard_coe_finset] at h

open MvPolynomial in
/-- **The height of the ideal generated by a finite set of variables is the size of that set.**
This is the dimension computation the counterexample needs: `(u, v)` has height two in
`k[u, v, w]`, `(u, w)` has height two and `(u, v, w)` has height three. -/
theorem height_span_image_X [IsDomain K] [IsNoetherianRing (MvPolynomial σ K)]
    (s : Finset σ) :
    (Ideal.span (X '' (s : Set σ) : Set (MvPolynomial σ K))).height = s.card :=
  le_antisymm (height_span_image_X_le s) (card_le_height_span_image_X s)

end Variables

end DCAG.ImprovementCounterexample

end
