/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedTensor/TorFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.Perfect.TorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedTensorStalk
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.DifferentialGradedAlgebra.Module.BalancedTensorProduct
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.MoreOnAlgebra.KFlat.ProjectiveResolution
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.InDegree
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOfModules.StalkSkyscraperAdjunction
public import Preliminaries.SheavesOfModules.StalkTensor
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# Vanishing of a cohomology sheaf on stalks

## Main results

* `AlgebraicGeometry.SheafOfModules.isZero_homologyFunctor_obj_iff_forall_stalk`: a cohomology sheaf
  of an object of `D(𝒪_X)` is zero if and only if it is zero at every stalk.

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
* [Stacks Project, Tag 08BQ](https://stacks.math.columbia.edu/tag/08BQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u d d'

namespace AlgebraicGeometry.SheafOfModules

/-! ### A single cohomology sheaf vanishes exactly when it vanishes on stalks -/

section SingleDegree

variable {X : TopCat.{u}}
  (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasDerivedCategory.{d} (_root_.SheafOfModules.{u} O)]
  [∀ x : X, HasDerivedCategory.{d'}
    (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X) O.obj x))]

/-- For an object `E` of `D(O)` the sheaf `H^i(E)` is zero if and only if `H^i(E_x)` is zero for
every point `x`. -/
theorem isZero_homologyFunctor_obj_iff_forall_stalk
    (E : DerivedCategory (_root_.SheafOfModules.{u} O)) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) i).obj E) ↔
      ∀ x : X, IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((stalkFunctor O x).mapDerivedCategory.obj E)) := by
  rw [isZero_iff_forall_isZero_stalkFunctor_obj]
  exact forall_congr' fun x ↦
    (Iso.isZero_iff (((stalkFunctor O x).mapDerivedCategoryHomologyIso i).app E)).symm

end SingleDegree

end AlgebraicGeometry.SheafOfModules

end
