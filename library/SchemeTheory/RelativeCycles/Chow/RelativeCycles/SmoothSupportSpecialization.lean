/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RelativeCycles/SmoothSupportSpecialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.CurveDeltaDimension
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.F6Rank128.FiberDimension
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import Preliminaries.Topology.Irreducible.GenericPoints
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import SchemeTheory.Varieties.Geometrically.PullbackStalk
public import SchemeTheory.Varieties.Geometrically.Reduced
public import Preliminaries.CommutativeAlgebra.PurelyInseparable.BaseChange
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.CommutativeAlgebra.Noetherian.TensorProduct
public import Preliminaries.CommutativeAlgebra.Smooth.Field
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.Base
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import SchemeTheory.Varieties.Defs.Fibre
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.Support
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.Field
public import SchemeTheory.Varieties.Defs.Dimension.Catenary
public import SchemeTheory.RelativeCycles.Chow.RelativeCycles.ModuleFamily
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.JacobsonDimension
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing
public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import Mathlib.Topology.Spectral.Prespectral
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicSectionPullback
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPullback
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.Schemes.FibreResidueField
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Regular.SMul
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Sheaves.CommRingCat
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
public import Preliminaries.ModulesOnSites.DifferentialsComparisonMap
public import SchemeTheory.ChowHomologyAndChernClasses.ChernCap42.DivisorOfSection
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalence.FlatPullbackPrincipalDivisor
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.GenericFibre
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.Schemes.Glueing.ProjectiveLineFiniteType
public import SchemeTheory.Schemes.Glueing.ProjectiveLineSeparated
public import SchemeTheory.Schemes.Glueing.ProjectiveLineUniversallyClosed
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import Mathlib.RingTheory.Polynomial.Ideal
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import SchemeTheory.Schemes.IdealSheafEqToHom
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Data.DFinsupp.Module
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Support
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.TFAE
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import SchemeTheory.MoreOnMorphisms.SourceMap
public import SchemeTheory.ChowHomologyAndChernClasses.RelativeCycles.SpecialFibreDimension
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.PropertiesOfSchemes.DiscreteValuation
public import SchemeTheory.RelativeCycles.Chow.RelativeCycles.SmoothSupportClopen
public import SchemeTheory.PicardSchemesOfCurves.SmoothCurveLocalDimension
public import SchemeTheory.PropertiesOfSchemes.NormalCoproduct
public import Preliminaries.CommutativeAlgebra.Smooth.RegularRing

/-!
# The support of a smooth relative cycle is open and closed

Let `S` be a locally Noetherian scheme, let `f : X ⟶ S` be smooth of relative dimension `r` and
let `α` be a relative `r`-cycle on `X/S`. Then the support of `α` is open and closed in `X`.
That is Lemma 0H5B, and `DCAG.Chow.isClopen_supportOfFamily_of_smoothOfRelativeDimension` is
it.

The reduction of the statement to the invariance of membership in the support along
specializations is
`SchemeTheory.RelativeCycles.Chow.RelativeCycles.SmoothSupportClopen`; this file supplies
that invariance.

A specialization `x ⤳ y` in `X` is realized by the generic-to-closed specialization on the
spectrum of a discrete valuation ring `R` mapping to `X`, and the base change
`X ×_S Spec R ⟶ Spec R` — smooth of relative dimension `r` again — carries a section through
which the two points are seen. So everything reduces to a morphism `p : Y ⟶ Spec R` smooth of
relative dimension `r` with a point `a` of the generic fibre specializing to a point `b` of the
special fibre.

There `Y` is regular, being smooth over the regular ring `R`, hence normal; on a locally
Noetherian normal scheme a connected component is open and, as an open subscheme, integral. So
the connected component of `b` is an open and closed integral subscheme, and `a` lies in it
because that component is open. Restricting the family to it — which preserves both the
valuative condition and the support, by
`StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SpecializationRestriction` — reduces the
statement to an integral total space.

On an integral total space the generic fibre is integral as well, and smooth of relative
dimension `r` over the fraction field, so its generic point has dimension `r` while every other
point has smaller dimension. The cycle on the generic fibre is therefore concentrated at that
generic point with some coefficient `n`, and *every* point of the generic fibre lies in the
support exactly when `n ≠ 0`. The same holds on the special fibre: if `n = 0` the cycle on the
generic fibre vanishes and so does its specialization, while if `n ≠ 0` that cycle — or its
negative — is effective with a nonzero coefficient at a point whose image is the generic point
of `Y`, which specializes to every point of `Y`, so the specialized cycle is supported
everywhere on the special fibre.

## Main results

* `AlgebraicGeometry.topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field`,
  `AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field` — a scheme
  smooth of relative dimension `n` over a field has dimension `n`, at every point and globally.

## Implementation notes

`AlgebraicGeometry.isRegular_of_smooth_over_regular` and
`DCAG.Chow.isIntegral_of_connectedSpace_of_isNormal` are the versions over a general affine
regular base of `AlgebraicGeometry.isRegular_of_smooth_over_field` and of the smooth-over-a-field
argument inlined in `DCAG.Chow.isIntegral_of_connectedSpace_of_smooth`; the proofs are the same
and the field versions are left where they are.

The codomain of `AlgebraicGeometry.Scheme.Hom.fiberToSpecResidueField` is `Spec κ(s)` with
`κ(s)` a `CommRingCat`, while the lemmas about schemes over a field are stated for `Spec (.of k)`
with `k` a type; the two agree definitionally but not up to the reducible unfolding that instance
search uses. Instances for the fibre morphism are therefore passed explicitly rather than
synthesized.

`[LocallyOfFiniteType f]` appears in the hypotheses of the main theorem although it follows from
smoothness: `DCAG.Chow.FamilyOfCycles f r` needs it to be stated at all, so it has to be an
instance argument of the statement rather than a consequence drawn inside the proof.

The source proves the stronger statement that the fibrewise coefficient function `x ↦ n_x` is
locally constant, and in the final step shrinks the total space, using the openness of the union
of the connected components of the fibres meeting a section (Section 37.29, Lemma 055R), so that
the fibres become connected. The argument here needs no such input: over a discrete valuation
ring the total space of a smooth morphism is regular, hence normal, so its connected components
are already open and closed and are integral as open subschemes.

## References

* [Stacks Project, Lemma 0H5B](https://stacks.math.columbia.edu/tag/0H5B)
* [Stacks Project, Definition 0H50](https://stacks.math.columbia.edu/tag/0H50)
* [Stacks Project, Lemma 0H51](https://stacks.math.columbia.edu/tag/0H51)
* [Stacks Project, Lemma 054F](https://stacks.math.columbia.edu/tag/054F)
* [Stacks Project, Tag 056S](https://stacks.math.columbia.edu/tag/056S)
* [Stacks Project, Tag 0B9D](https://stacks.math.columbia.edu/tag/0B9D)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 0B9D.** A scheme smooth of relative dimension `n` over a field has
topological Krull dimension `n` at every point: the structure morphism has a single fibre,
which is the scheme itself, and the fibre dimension of a morphism smooth of relative dimension
`n` is `n` at every point. -/
theorem topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field
    {k : Type u} [Field k] {Y : Scheme.{u}} (n : ℕ) (p : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n p] (y : Y) :
    topologicalKrullDimAt Y y = (n : WithBot ℕ∞) := by
  have hfiber := fiberDimensionAt_eq_of_smoothOfRelativeDimension p n y
  have hpre : p ⁻¹' {p y} = Set.univ := by
    ext z
    change p z = p y ↔ True
    exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩
  let e : p.fiber (p y) ≃ₜ Y :=
    (p.fiberHomeo (p y)).trans ((Homeomorph.setCongr hpre).trans (Homeomorph.Set.univ Y))
  have he : e (p.asFiber y) = y := by
    simp [e, Scheme.Hom.asFiber]
    rfl
  have hdim : topologicalKrullDimAt (p.fiber (p y)) (p.asFiber y) =
      topologicalKrullDimAt Y y := by
    simpa only [he] using topologicalKrullDimAt_eq_of_homeomorph e (p.asFiber y)
  rw [← hdim, hfiber]

/-- A nonempty scheme smooth of relative dimension `n` over a field has topological Krull
dimension `n`: its dimension at every point is `n`. -/
theorem topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field
    {k : Type u} [Field k] {Y : Scheme.{u}} [Nonempty Y] (n : ℕ) (p : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n p] : topologicalKrullDim Y = (n : WithBot ℕ∞) := by
  have hloc (y : Y) : localKrullDim Y y = (n : WithBot ℕ∞) := by
    rw [← topologicalKrullDimAt_eq_localKrullDim]
    exact topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field n p y
  rw [topologicalKrullDim_eq_iSup_localKrullDim, iSup_congr hloc, iSup_const]

end AlgebraicGeometry

end
