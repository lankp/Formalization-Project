/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/EulerChar/HilbertPolynomialNumerical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.DerivedCategories.AffineMorphismCohomology.AcyclicQuasiIso
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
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
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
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
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.ProjTwistPowers.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjOfPolynomialOneVariable
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistSection.Basic
public import SchemeTheory.Divisors.ProjIdealSheaf.Basic
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import SchemeTheory.Varieties.EulerChar.Cohomology
public import SchemeTheory.Varieties.EulerChar.ProperVanishing
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.FieldExtension
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport

/-!
# The twisting sheaves of projective space of dimension zero

On projective space of dimension zero over a scheme, every twisting sheaf `𝒪(d)`, `d ∈ ℤ`, is
isomorphic to the structure sheaf. Over a ring `A` the space is `Proj A[T₀]`, where the section `T₀`
of `𝒪(1)` vanishes nowhere.

## Main definitions

* `AlgebraicGeometry.unitModuleIsoTwistingSheafOneOneVariable`: the isomorphism `𝒪 ≅ 𝒪(1)` on
  `Proj A[T₀]`.
* `AlgebraicGeometry.twistingSheafIsoUnitModuleOneVariable`: the isomorphisms `𝒪(d) ≅ 𝒪` on
  `Proj A[T₀]`.
* `AlgebraicGeometry.projectiveTwistingSheafZeroIsoUnit`: the isomorphisms `𝒪(d) ≅ 𝒪` on projective
  space of dimension zero over a scheme.

## Main results

* `AlgebraicGeometry.isIso_unitHomEquiv_symm_of_nonvanishingOpen_eq_top`: a global section of an
  invertible module that vanishes nowhere defines an isomorphism from the structure sheaf.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01MW](https://stacks.math.columbia.edu/tag/01MW)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

section TwistsOnProjectiveZero

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Let `L` be an invertible module on a ringed space `X` with local stalks. If a global section `s`
of `L` vanishes nowhere, then multiplication by `s` is an isomorphism `𝒪_X ⟶ L`. -/
@[ega "0 5.5.2" "special case"]
theorem isIso_unitHomEquiv_symm_of_nonvanishingOpen_eq_top
    {X : RingedSpace.{u, u}}
    [∀ x : X.carrier, IsLocalRing (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X x)]
    (L : SheafOfModules.{u} (structureSheafRing X))
    [DCAG.SheafOfModules.IsInvertible X.presheaf (structureSheafRing X).property L]
    (s : L.sections) (h : DCAG.SheafOfModules.nonvanishingOpen L s = ⊤) :
    IsIso (L.unitHomEquiv.symm s) := by
  refine DCAG.SheafOfModules.isIso_of_isIso_val_app _ fun A ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  exact DCAG.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen L s A.unop (h ▸ le_top)

/-- The isomorphism `𝒪 ≅ 𝒪(1)` on `Proj A[T₀]` given by multiplication by the section `T₀` of
`𝒪(1)`. -/
def unitModuleIsoTwistingSheafOneOneVariable (A : Type u) [CommRing A] :
    DCAG.Ample.unitModule (Proj (MvPolynomial.homogeneousSubmodule (Fin 1) A)) ≅
      ProjectiveSpectrum.Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 1) A) 1 := by
  have hf : (MvPolynomial.X 0 : MvPolynomial (Fin 1) A) ∈
      MvPolynomial.homogeneousSubmodule (Fin 1) A 1 := MvPolynomial.isHomogeneous_X A 0
  have : DCAG.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (Fin 1) A)).toRingedSpace.presheaf
      (structureSheafRing (AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (Fin 1) A)).toRingedSpace).property
      (DCAG.ProjTwistSection.twistingModule
        (MvPolynomial.homogeneousSubmodule (Fin 1) A) 1) :=
    DCAG.AlgebraicGeometry.ProjDegreeOne.isInvertible_twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Fin 1) A)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 1) A) 1
  have htop : DCAG.SheafOfModules.nonvanishingOpen
      (X := (Proj (MvPolynomial.homogeneousSubmodule (Fin 1) A)).toRingedSpace)
      (DCAG.ProjTwistSection.twistingModule (MvPolynomial.homogeneousSubmodule (Fin 1) A) 1)
      (DCAG.ProjTwistSection.homogeneousSection
        (MvPolynomial.homogeneousSubmodule (Fin 1) A) (MvPolynomial.X 0) hf) = ⊤ := by
    exact top_le_iff.mp ((ProjectiveSpace.oneVariable_basicOpen_X_zero_eq_top A).symm.le.trans
      (DCAG.ProjTwistSection.basicOpen_le_nonvanishingOpen_homogeneousSection
        (MvPolynomial.homogeneousSubmodule (Fin 1) A) (MvPolynomial.X 0) hf))
  let φ : DCAG.Ample.unitModule (Proj (MvPolynomial.homogeneousSubmodule (Fin 1) A)) ⟶
      ProjectiveSpectrum.Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 1) A) 1 :=
    (DCAG.ProjTwistSection.twistingModule
      (MvPolynomial.homogeneousSubmodule (Fin 1) A) 1).unitHomEquiv.symm
        (DCAG.ProjTwistSection.homogeneousSection
          (MvPolynomial.homogeneousSubmodule (Fin 1) A) (MvPolynomial.X 0) hf)
  have : IsIso φ := isIso_unitHomEquiv_symm_of_nonvanishingOpen_eq_top _ _ htop
  exact asIso φ

/-- The isomorphism `𝒪(d) ≅ 𝒪` on `Proj A[T₀]`, for every integer `d`. -/
def twistingSheafIsoUnitModuleOneVariable (A : Type u) [CommRing A] (d : ℤ) :
    ProjectiveSpectrum.Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 1) A) d ≅
      DCAG.Ample.unitModule (Proj (MvPolynomial.homogeneousSubmodule (Fin 1) A)) :=
  (DCAG.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf
      (MvPolynomial.homogeneousSubmodule (Fin 1) A)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 1) A) d).symm ≪≫
    DCAG.RelativeAmple.tensorPowModuleIsoUnitModule
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 1) A))
      (ProjectiveSpectrum.Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 1) A) 1)
      (unitModuleIsoTwistingSheafOneOneVariable A).symm d

/-- The isomorphism `𝒪(d) ≅ 𝒪` on projective space of dimension zero over a scheme `S`, for every
integer `d`, where `𝒪(d)` is the inverse image of the twisting sheaf of `Proj ℤ[T₀]`. -/
def projectiveTwistingSheafZeroIsoUnit (S : Scheme.{u}) (d : ℤ) :
    (Scheme.Modules.pullback (projectiveSpaceOver.toIntegralAtUniverse 0 S)).obj
        (ProjectiveSpectrum.Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) (ULift.{u} ℤ)) d) ≅
      DCAG.Ample.unitModule (projectiveSpaceOver 0 S) :=
  (Scheme.Modules.pullback (projectiveSpaceOver.toIntegralAtUniverse 0 S)).mapIso
      (twistingSheafIsoUnitModuleOneVariable (ULift.{u} ℤ) d) ≪≫
    DCAG.RelativeAmple.pullbackUnitModuleIso
      (projectiveSpaceOver.toIntegralAtUniverse 0 S)

end TwistsOnProjectiveZero

end AlgebraicGeometry

end
