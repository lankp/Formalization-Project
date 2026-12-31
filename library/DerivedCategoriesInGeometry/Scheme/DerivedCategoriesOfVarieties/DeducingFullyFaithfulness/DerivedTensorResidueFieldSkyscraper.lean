/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/DeducingFullyFaithfulness/DerivedTensorResidueFieldSkyscraper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoherentModuleStalk
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import Mathlib
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaClosedEmbeddingUnconditional
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison
public import Preliminaries.SheavesOfModules.Skyscraper
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.NoetherianInduction
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic
public import SchemeTheory.PropertiesOfSchemes.StalkRingComparison

/-!
# The skyscraper sheaf of a residue field

Let `X` be a scheme and `x` a point of `X`. The skyscraper sheaf `𝒪_x` is the `𝒪_X`-module with
value the residue field `κ(x)` at `x`.

## Main definitions

* `AlgebraicGeometry.residueFieldModuleCat`: the residue field `κ(p)` as a module.
* `AlgebraicGeometry.residueFieldStalkModule`: `κ(x)` as a module over the stalk at `x` of the sheaf
  of rings.
* `AlgebraicGeometry.residueFieldSkyscraperSheaf`: the sheaf `𝒪_x`.

## References

* [Stacks Project, Tag 0G02](https://stacks.math.columbia.edu/tag/0G02)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] DCAG.AssociatedSheaf.hasModuleSheafify
  DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective

namespace AlgebraicGeometry

/-- The residue field `κ(p)` of a prime ideal, as a module over the ring. -/
def residueFieldModuleCat {R : Type u} [CommRing R] (p : Ideal R) [p.IsPrime] :
    ModuleCat.{u} R :=
  ModuleCat.of R p.ResidueField

/-- The residue field `κ(x)` at a point of a scheme, as a module over the stalk at `x` of the sheaf
of rings. -/
def residueFieldStalkModule (X : Scheme.{u}) (x : X) :
    ModuleCat.{u} (ToType (DCAG.StalkRingComparison.stalkRing X x)) :=
  residueFieldModuleCat
    (IsLocalRing.maximalIdeal (ToType (DCAG.StalkRingComparison.stalkRing X x)))

/-- The skyscraper sheaf `𝒪_x` of `𝒪_X`-modules at `x` with value `κ(x)`. -/
def residueFieldSkyscraperSheaf (X : Scheme.{u}) (x : X) :
    SheafOfModules.{u} X.ringCatSheaf :=
  SheafOfModules.skyscraperObj X.ringCatSheaf x (residueFieldStalkModule X x)

end AlgebraicGeometry
