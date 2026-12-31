/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProjectiveBundleFormula/FreeTower/IntegralModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.TensorProduct
public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundle.Flat
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundleFormula.FreeTower.TautologicalTuple
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.CohomologyOfSchemes.HypersurfaceCohomology
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceZero
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceNoetherian.Basic
public import SchemeTheory.DeRhamCohomology.DeRham.ProjectiveSpaceZero
public import SchemeTheory.Divisors.CartierCentre
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.Divisors.EffectiveCartier.UFDExtensionInvertibleGlobal
public import SchemeTheory.Divisors.ProjectiveBundle.Proper
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalRankTwo
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Differentials.FormallyUnramified
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Varieties.Curve.SectionDegree

/-!
# Projective space over the integers

`ℙⁿ_ℤ = Proj ℤ[T₀, …, Tₙ]` is integral, and it is flat, proper and of finite type over the spectrum
of `ℤ`.

## Main definitions

* `DCAG.Chow.FreeTower.projectiveSpaceOverTerminalIso`: `ℙⁿ` over the terminal scheme is the
  integral model.

## Main results

* `DCAG.Chow.FreeTower.isIntegral_projectiveSpaceAtUniverse`: `ℙⁿ_ℤ` is integral.
* `DCAG.Chow.FreeTower.locallyOfFiniteType_terminal_from`: `ℙⁿ_ℤ ⟶ Spec ℤ` is locally of finite
  type.
* `DCAG.Chow.FreeTower.flat_terminal_from`: `ℙⁿ_ℤ ⟶ Spec ℤ` is flat.
* `DCAG.Chow.FreeTower.isProper_terminal_from`: `ℙⁿ_ℤ ⟶ Spec ℤ` is proper.

## References

* [Stacks Project, Tag 01ND](https://stacks.math.columbia.edu/tag/01ND)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow.FreeTower

attribute [local instance] MvPolynomial.gradedAlgebra

attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

variable (n : ℕ)

/-- `ℙⁿ_ℤ` is integral. -/
instance isIntegral_projectiveSpaceAtUniverse : IsIntegral (projectiveSpaceAtUniverse.{u} n) :=
  DCAG.AlgebraicGeometry.ProjPolyChart.isIntegral_proj (ULift.{u} ℤ) n

/-- `ℙⁿ` over the terminal scheme is the integral model. -/
def projectiveSpaceOverTerminalIso :
    projectiveSpaceOver n (⊤_ Scheme.{u}) ≅ projectiveSpaceAtUniverse.{u} n :=
  have : IsIso (terminal.from (⊤_ Scheme.{u})) :=
    isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  asIso (pullback.snd (terminal.from (⊤_ Scheme.{u}))
    (terminal.from (projectiveSpaceAtUniverse.{u} n)))

/-- `ℙⁿ_ℤ ⟶ Spec ℤ` is locally of finite type. -/
instance locallyOfFiniteType_terminal_from :
    LocallyOfFiniteType (terminal.from (projectiveSpaceAtUniverse.{u} n)) :=
  locallyOfFiniteType_terminal_from_projectiveSpaceAtUniverse n

/-- `ℙⁿ_ℤ ⟶ Spec ℤ` is flat. -/
instance flat_terminal_from : Flat (terminal.from (projectiveSpaceAtUniverse.{u} n)) :=
  flat_terminal_from_projectiveSpaceAtUniverse n

/-- `ℙⁿ_ℤ ⟶ Spec ℤ` is proper. -/
instance isProper_terminal_from : IsProper (terminal.from (projectiveSpaceAtUniverse.{u} n)) := by
  have : IsProper (pullback.fst (terminal.from (⊤_ Scheme.{u}))
      (terminal.from (projectiveSpaceAtUniverse.{u} n))) :=
    isProper_projectiveSpaceOver n _
  rw [show terminal.from (projectiveSpaceAtUniverse.{u} n) =
    (projectiveSpaceOverTerminalIso n).inv ≫ pullback.fst (terminal.from (⊤_ Scheme.{u}))
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) from terminal.hom_ext _ _]
  infer_instance

end DCAG.Chow.FreeTower
