/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FunctorsAndMorphisms/CoherentKernels/QuasiFiniteSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSupport
public import Mathlib.RingTheory.LocalRing.Length
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.Base
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.Field
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.Varieties.Defs.Dimension.Catenary
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Varieties.Defs.Fibre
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
public import SchemeTheory.RelativeCycles.Chow.RelativeCycles.ModuleFamily
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.JacobsonDimension
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Multiplicity
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.Divisors.Reflexive.Basic
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.Schemes.FibreResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing
public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.HopkinsLevitzki
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import SchemeTheory.RelativeCycles.Chow.RelativeCycles.ModuleRestriction
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange
public import Preliminaries.SheavesOnSpaces.PullbackTensor.StalkFormula
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.InverseSystemsOnASpace
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Preliminaries.SetTheory.Pullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.ZeroDimensionalTestModules
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismEuler.Basic
public import SchemeTheory.Varieties.BirationalCurveFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Abelian
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.EulerCharVanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.FiberRank.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import Preliminaries.CohomologyOfSheaves.ProjectionFormula.Locality
public import SchemeTheory.Varieties.TensorEulerZeroDim.FiniteRank
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport
public import SchemeTheory.Varieties.EulerChar.ProperVanishing
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderCokernels
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.CategoryTheory.Presentable.Finite
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.FiniteTypeEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPostcomposition
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFilteredColimits
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFilteredColimitsSections
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.Sheafify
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
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.Coherent
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectColimit
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import Preliminaries.Topology.Spectral.InverseLimits
public import Preliminaries.SheavesOfModules.Coherent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-finiteness of the support of an exact kernel

Let `k` be a field, let `X` and `Y` be schemes of finite type over `k` with `X` separated, and
let `𝒦` be a coherent module on `X ×_k Y`. If the integral transform
`F_𝒦 = pr_{2,*}(𝒦 ⊗ pr₁^*(-))` is right exact and sends coherent modules to coherent modules,
then the scheme-theoretic support `Z` of `𝒦` is locally quasi-finite over `Y`. This is the
quasi-finiteness step of the proof of [Stacks, Tag 0FZN].

The argument is the one of the source, arranged so that it applies at every point of `Y`:

* for a closed point `x ∈ X` and a point `p ∈ Supp 𝒦` over `x`, the point `pr₂ p` lies in the
  support of `F_𝒦(𝒪_x)`, where `𝒪_x = 𝒪_X/𝔪_x`;
* for pairwise distinct closed points `x₁, …, xₙ` the map `𝒪_X ⟶ ⨁ᵢ 𝒪_{xᵢ}` is an epimorphism,
  so by right exactness the stalk of `F_𝒦(𝒪_X)` at `y` surjects jointly onto the nonzero stalks
  of the `F_𝒦(𝒪_{xᵢ})`; as `F_𝒦(𝒪_X)` is coherent, only finitely many closed points `x`
  contribute to a given `y`;
* over a closed point `y`, every point of the fibre of `Z ⟶ Y` closed in `X ×_k Y` lies over
  one of these finitely many `x`, and over each of them there are only finitely many points of
  `X ×_k Y` above `y`, because `κ(x)` is finite over `k`; the fibre is a Jacobson space, so it
  is finite;
* a morphism of finite type to a Jacobson scheme with finite fibres over the closed points is
  locally quasi-finite, because its non-quasi-finite locus is closed.

## Implementation notes

The structure sheaf of a closed point is `AlgebraicGeometry.pointTestModule x 1`, the direct
image of the structure sheaf of the closed subscheme `{x}`. The support of `F_𝒦(𝒪_x)` is
computed without identifying `𝒦 ⊗ pr₁^*𝒪_x` with a direct image from `x ×_k Y`: that module is
supported in `pr₁⁻¹{x}`, whose part over an affine open `V ⊆ Y` lies in the affine open
`pr₁⁻¹U ∩ pr₂⁻¹V` for an affine open `U ∋ x`, and a section over that affine open extends by
zero to `pr₂⁻¹V`.

## References

* [Stacks Project, Tag 0FZN](https://stacks.math.columbia.edu/tag/0FZN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

namespace AlgebraicGeometry.CoherentKernels

/-! ### Points of the support of a direct image -/

/-- Over a local ring, the tensor product of two nonzero finite modules is nonzero: both
surject onto the residue field, and so the tensor product surjects onto `κ ⊗ κ ≠ 0`. -/
@[ega "0 1.7.5"]
theorem nontrivial_tensorProduct_of_finite {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R M]
    [Module.Finite R N] [Nontrivial M] [Nontrivial N] : Nontrivial (M ⊗[R] N) := by
  obtain ⟨χ, hχ⟩ := DCAG.Support.exists_surjective_toResidueField (R := R) (M := M)
  obtain ⟨ψ, hψ⟩ := DCAG.Support.exists_surjective_toResidueField (R := R) (M := N)
  have : Nontrivial (IsLocalRing.ResidueField R ⊗[R] IsLocalRing.ResidueField R) :=
    RingHom.domain_nontrivial
      (Algebra.TensorProduct.lmul' R (S := IsLocalRing.ResidueField R)).toRingHom
  exact (TensorProduct.map_surjective hχ hψ).nontrivial

end AlgebraicGeometry.CoherentKernels

end
