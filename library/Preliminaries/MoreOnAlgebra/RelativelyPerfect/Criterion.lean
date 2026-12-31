/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/Criterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension
public import Preliminaries.CommutativeAlgebra.MvPolynomial.RegularRing
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.MoreOnAlgebra.Absolute
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.Flat
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Finite
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import Preliminaries.MoreOnAlgebra.TorAmplitude.GlobalDimension
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Tor modules of a K-flat complex

Let `P` be a K-flat complex of modules over a commutative ring `R` and `M` an `R`-module. The
cohomology of `P ⊗ P(M)`, for the chosen projective resolution `P(M)` of `M`, is that of the complex
`P ⊗ M`.

## Main definitions

* `PseudoCoherence.derivedTensorHomologyIsoTermwise`: the isomorphism.

## References

* [Stacks Project, Tag 0GHJ](https://stacks.math.columbia.edu/tag/0GHJ)
* [Stacks Project, Tag 064K](https://stacks.math.columbia.edu/tag/064K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Let `P` be a K-flat complex. The cohomology of `P ⊗ P(M)`, for the chosen projective resolution
`P(M)` of `M`, is that of the complex `P ⊗ M`. -/
def derivedTensorHomologyIsoTermwise {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : P.KFlat) (M : ModuleCat.{u} R) (i : ℤ) :
    DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomology P M i ≅
      (DCAG.TorAmplitude.Termwise.tensorComplex P M).homology i := by
  let π := (tensorLeft P).map (ProjectiveResolution.of M).π'
  have : QuasiIso π := DCAG.TorAmplitude.quasiIso_tensorLeft_map P hP _
  exact isoOfQuasiIsoAt π i ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
      (DCAG.TorAmplitude.tensorSwapIso P
          ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) ≪≫
        DCAG.TorAmplitude.FaithfullyFlat.singleTensorLeftMapHomologicalComplexIso M P ≪≫
        (NatIso.mapHomologicalComplex (BraidedCategory.tensorLeftIsoTensorRight M)
          (ComplexShape.up ℤ)).app P)

end PseudoCoherence
