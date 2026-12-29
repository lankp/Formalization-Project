/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Algebraization/CoherentTripleStalkKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.IdealOfClosedSubscheme.Basic
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTriple
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.Length
public import SchemeTheory.Schemes.Modules.TildeExactness
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTripleLength
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.TFAE
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.CohomologyOfSchemes.PushforwardCoherent
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.FirstDisplaySurjectivity
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.Pasting
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSmul.Coherence
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultipleComparison.Basic
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectExtension
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import SchemeTheory.PropertiesOfSchemes.SubobjectSubmodule
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.StalkTensorRing
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.Varieties.PicardBaseChange.PuncturedSpectrumCompletion
public import SchemeTheory.Divisors.Reflexive.DoubleDual
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasiCoherent.LocallyFreeSite
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.PropertiesOfSchemes.FormalGeometry.CompletionCriteria.OpenExtension
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.RingEquiv
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.EssentiallyFiniteType
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import SchemeTheory.Schemes.ResolutionsAndBounds.SubmoduleFactorAffine
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.RingHom.Surjective

/-!
# The kernel of the stalk map of the punctured closed immersion

Let `A` be a local ring and `f ∈ A`. The *punctured closed immersion*
`DCAG.Algebraization.puncturedClosedFibreRestriction` is the restriction of the closed immersion
`Spec (A / fA) ⟶ Spec A` to the punctured spectrum of `A`. This file computes the kernel of the
map it induces on local rings: at a point `p'` of the punctured closed fibre it is the principal
ideal generated by the germ of `f`,

  `ker 𝒪_{U, q} ⟶ 𝒪_{U', p'} = (germ_q f)`,

where `U` is the punctured spectrum, `U'` the punctured closed fibre and `q` the image of `p'`.

## Main results

This is one of the two stalk computations the closed-fibre monicity of the third clause of
`DCAG.Algebraization.HasHilbertInductionStep` was waiting on; the other is in
`StacksFrontier.AlgebraicGeometry.Algebraization.CoherentTripleCokernelStalk`, and the consumer
that joins them is
`StacksFrontier.AlgebraicGeometry.Algebraization.CoherentTripleAssociatedPointsTransfer`.

## Implementation notes

The commutative algebra is `AlgebraicGeometry.stalkMap_quotient_ker`, Tag 01IG for
`Spec (R / I) ⟶ Spec R`, which identifies the kernel with `I R_p` through
`AlgebraicGeometry.quotientPrime`. What is added here is, first, the observation that every
point of `Spec (A / fA)` *is* such a `quotientPrime`, namely of its own contraction — that is
`DCAG.Algebraization.eq_quotientPrime`, by `Ideal.map_comap_of_surjective` — and second the
two transports: along the restriction of the morphism to an open of the target, and along the
identification of the germ of `DCAG.Algebraization.scalarGlobal` with the germ of `f`.

Both transports are written in term mode rather than with `rw`. The reason is specific:
`AlgebraicGeometry.morphismRestrictStalkMap` is stated at `x.1` for `x` a point of
`f ⁻¹ᵁ U`, whose type is the carrier of a *scheme* while the subtype projection expects the
carrier of an *open*; the two are definitionally equal but not at the reducible transparency
`kabstract` uses, so a goal mentioning `x.1` is rejected as not type-correct and every rewrite
into it fails with "did not find an occurrence". `exact` and `congrArg` elaborate at default
transparency and are unaffected. The one `rw` that survives,
`Scheme.Opens.germ_stalkIso_hom_assoc`, is given all its explicit arguments, which leaves the
pattern with no metavariable whose type needs that reduction.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry IsLocalRing

universe u

namespace DCAG.Algebraization

/-- The inclusion of the closed fibre is a closed immersion. -/
instance isClosedImmersion_closedImmersion (A : Type u) [CommRing A] (f : A) :
    IsClosedImmersion (closedImmersion A f) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

end DCAG.Algebraization

end
