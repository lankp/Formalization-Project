/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjTwistChartBridge/ThetaTagShape.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.CategoryTheory.Category.Basic
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.VeroneseGrading
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDegreeZeroIso
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.ModulesOnSites.Sheaf.PullbackGradedAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerInteger
public import Preliminaries.SheavesOfModules.EvaluationZero
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import Preliminaries.SheavesOfModules.TensorPowerAssoc.Integer
public import Preliminaries.SheavesOnSpaces.PullbackTensor.GradedAlgebra
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.AmpleImmersionReduction.Generation
public import SchemeTheory.ConstructionsOfSchemes.Category.ModuleCat.Sheaf.DegreeZeroLocalizationArbitraryDegree
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartRatioPullback
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjDegreeOneRepresents
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import SchemeTheory.ConstructionsOfSchemes.MorphismsIntoProj
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Chart
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.TwistPowers
public import SchemeTheory.ConstructionsOfSchemes.ProjShared.RelevantCover
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistPowers.Clause
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Ratio
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjInvertibleMorphism.ClauseTwoRepresenting
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineBaseHom
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineFdRepresentable
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeronese
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartDegreeOpenEquiv
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.DegreeOpenCover
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentPullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleUnique
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionFunctor
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistQcoh.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.RelativeProjFlat.Basic
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaRestrictionSections
public import SchemeTheory.MorphismsOfSchemes.Affine.MorphismRestrictAppTop
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.MorphismsOfSchemes.ChartImmersionFinish.Basic
public import SchemeTheory.MorphismsOfSchemes.Conormal.AffineCoborder
public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.DegreeOne

/-!
# The morphism to the relative `Proj` associated to a quadruple

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`, `f : T ⟶ S` a morphism and `(d, ℒ, ψ)` a
quadruple over `f` with `d ≥ 1`. It gives a morphism `r_{d, ℒ, ψ}` over `S` from `T` to the relative
`Proj` of `𝒜`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjTwistChartBridge.thetaMorphism`: the morphism `r_{d, ℒ, ψ}`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjTwistChartBridge.thetaMorphism_eq_homEquiv_symm`: it is the
  morphism with the class of the quadruple as its point.
* `DCAG.AlgebraicGeometry.RelativeProjTwistChartBridge.thetaMorphism_comp_toBase`: it is a morphism
  over `S`.

## References

* [Stacks Project, Tag 01O1](https://stacks.math.columbia.edu/tag/01O1)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
open DCAG.AlgebraicGeometry.RelativeProjTwists
universe u

namespace DCAG.AlgebraicGeometry.RelativeProjTwistChartBridge

variable {S T : Scheme.{u}} {A : SheafGradedAlgebra.{u} S} {d : ℕ} {f : T ⟶ S}

/-- The morphism `r_{d, ℒ, ψ}` from `T` to the relative `Proj` associated to a quadruple of degree
`d ≥ 1`. It is the composite of the morphism `T ⟶ U_d` given by its class in `F_d(T)` with the
inclusion. -/
def thetaMorphism (hd : 0 < d) (P : Quadruple f (situationAlgebra A) (d : ℤ)) :
    T ⟶ (relativeProj A).scheme :=
  Fd.homDegreeOpen A (relativeProj A) hd (Fd.mk f P) ≫
    ((relativeProj A).degreeOpen d).ι

/-- The morphism `r_{d, ℒ, ψ}` is the one whose point is the class of the quadruple in `F(T)`. -/
theorem thetaMorphism_eq_homEquiv_symm (hd : 0 < d)
    (P : Quadruple f (situationAlgebra A) (d : ℤ)) :
    thetaMorphism hd P =
      (relativeProjRepresentableByFunctor A).homEquiv.symm
        (RelativeProjInvertibleMorphism.F.toLim A (F.mk f (by exact_mod_cast hd) P)) := by
  refine Eq.trans ?_ (RelativeProjInvertibleMorphism.F.classifyingMorphism_mk A hd P).symm
  rw [canonicalIso_relativeProj, Iso.refl_inv]
  exact (Category.comp_id _).symm

/-- The morphism `r_{d, ℒ, ψ}` is a morphism over `S`. -/
theorem thetaMorphism_comp_toBase (hd : 0 < d) (P : Quadruple f (situationAlgebra A) (d : ℤ)) :
    thetaMorphism hd P ≫ (relativeProj A).toBase = f := by
  rw [thetaMorphism, Category.assoc]
  exact Fd.homDegreeOpen_comp_toBase A (relativeProj A) hd (Fd.mk f P)

end DCAG.AlgebraicGeometry.RelativeProjTwistChartBridge

end
