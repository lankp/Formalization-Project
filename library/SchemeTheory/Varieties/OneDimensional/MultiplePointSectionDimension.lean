/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/OneDimensional/MultiplePointSectionDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Data.ENat.BigOperators
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Tactic
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.CommutativeAlgebra.Category.Ring.UnitsFunctor
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.TensorProductSections
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.Divisors.InvertibleSheafPullback
public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.ZeroSchemeCanonicalSection
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Varieties.Cohomology.ZeroDimensionalSupport.Vanishing
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection
public import SchemeTheory.Varieties.CurveDegreeTensor.Devissage
public import SchemeTheory.Varieties.Defs.Dimension.Components

/-!
# The degree of the invertible sheaf of a divisor as a function of the divisor

Let `f : X ⟶ Spec k` be a scheme over a field. For an ideal sheaf `D` on `X`, the integer
`∑ₙ (-1)ⁿ dim_k Hⁿ(X, 𝒪_X(D)) - ∑ₙ (-1)ⁿ dim_k Hⁿ(X, 𝒪_X)` is defined without assuming that
`𝒪_X(D)` is invertible. If `X` is proper of dimension at most one and `𝒪_X(D)` is invertible, it is
the degree of `𝒪_X(D)`.

## Main definitions

* `AlgebraicGeometry.divisorInvertibleDegree`: the degree of `𝒪_X(D)` as a function of `D`.

## Main results

* `AlgebraicGeometry.invertibleCurveDegree_eq_divisorInvertibleDegree`: the degree of an invertible
  sheaf `𝒪_X(D)` is the value of this function at `D`.

## References

* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Divisors

universe u

namespace AlgebraicGeometry

/-! ### The degree of `𝒪_X(D)` as a function of `D` -/

/-- The degree of `𝒪_X(D)` on a scheme `X` over a field `k`, as a function of the ideal sheaf `D`:
the integer `∑ₙ (-1)ⁿ dim_k Hⁿ(X, 𝒪_X(D)) - ∑ₙ (-1)ⁿ dim_k Hⁿ(X, 𝒪_X)`. It is defined for every `D`,
also when `𝒪_X(D)` is not invertible. -/
noncomputable def divisorInvertibleDegree (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (D : X.IdealSheafData) : ℤ :=
  (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Module.finrank k (cohomologyOverField k f (modulesInvertibleSheaf D) n) : ℤ)) -
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Module.finrank k
        (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) n) : ℤ))

/-- On a scheme `X` of dimension at most one, proper over a field, the degree of an invertible sheaf
`𝒪_X(D)` is `divisorInvertibleDegree k f D`. -/
theorem invertibleCurveDegree_eq_divisorInvertibleDegree (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    (D : X.IdealSheafData)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (modulesInvertibleSheaf D)] :
    invertibleCurveDegree k f hdim (modulesInvertibleSheaf D) =
      divisorInvertibleDegree k f D := rfl

end AlgebraicGeometry
