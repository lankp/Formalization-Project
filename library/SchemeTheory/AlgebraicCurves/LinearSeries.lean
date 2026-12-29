/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/LinearSeries.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import Preliminaries.SheavesOfModules.AmpleH1Vanishing.Sections
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.OverField
public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import SchemeTheory.Varieties.AmpleCurve.Basic
public import SchemeTheory.Varieties.ComponentIntersectionDimensionOne.Basic
public import SchemeTheory.MorphismsOfSchemes.HProjectiveProper.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.Basic
public import SchemeTheory.Varieties.ProjectiveSpaceSections.Preimage
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAvoidance.FromAmple
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Covering
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Divisors.Morphisms.FiniteLocallyFree.Norm
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Preliminaries.SheavesOfModules.InvertibleBridge.Basic
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.PropertiesOfSchemes.NonvanishingAffineIntersection.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Divisors.NormInvertible.Basic
public import Preliminaries.CohomologyOfSheaves.NormInvertible.Generators
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Ample
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
public import SchemeTheory.PropertiesOfSchemes.AmplePredicateBridge.Basic
public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.Divisors.RegularSectionIntegral
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.Divisors.ZeroSchemeExactSequenceTwist
public import SchemeTheory.Varieties.EulerCharAdditivity.TwoOutOfThree
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.CohomologyOfSchemes.ProperAmpleCohomology.Basic
public import SchemeTheory.Varieties.Curve.Degree
public import SchemeTheory.Varieties.Curve.SectionDegree
public import Preliminaries.CohomologyOfSheaves.Homology.StrictlyPerfectRestriction
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison

/-!
# Linear series on a proper curve

A *linear series* of degree `d` and dimension `r`, classically a `𝔤^r_d`, on a proper scheme of
dimension at most one over a field `k` is an invertible sheaf of degree `d` together with an
`(r + 1)`-dimensional subspace of its space of global sections. Passing to a subspace of a linear
series produces a linear series of the same degree and any smaller dimension.

## Main results

* `AlgebraicGeometry.finrank_cohomologyOverField_unit_zero_eq_one`: on a scheme over `k` whose only
  global functions are the constants, `dim_k H⁰(X, 𝒪_X) = 1`.

## References

* [Stacks Project, Tag 0CCN](https://stacks.math.columbia.edu/tag/0CCN)
* [Stacks Project, Tag 0CCQ](https://stacks.math.columbia.edu/tag/0CCQ)
* [Stacks Project, Tag 0CCS](https://stacks.math.columbia.edu/tag/0CCS)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 0B5T](https://stacks.math.columbia.edu/tag/0B5T)
* [Stacks Project, Tag 0B5X](https://stacks.math.columbia.edu/tag/0B5X)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-! ### Degree-zero cohomology as global sections -/

/-- Degree-zero cohomology over the base field is the module of global sections, with scalars
restricted along the structure morphism. -/
private def cohomologyOverFieldZeroIsoEvaluation (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (F : X.Modules) :
    cohomologyOverField k f F 0 ≅
      (ModuleCat.restrictScalars
          ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).obj
        ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))).obj F) :=
  (ModuleCat.restrictScalars _).mapIso
    ((SheafOfModules.evaluation X.ringCatSheaf
      (Opposite.op (⊤ : X.Opens))).rightDerivedZeroIsoSelf.app F)

/-- On a scheme over a field whose only global functions are the constants, the degree-zero
cohomology of the structure sheaf is one-dimensional. -/
public theorem finrank_cohomologyOverField_unit_zero_eq_one {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] :
    Module.finrank k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 0) = 1 := by
  have happ : (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop := by
    rw [show f.appLE ⊤ ⊤ (by simp) = f.appTop from by
      simpa [Scheme.Hom.appTop] using f.appLE_eq_app (U := ⊤)]
  have hρ :
      Function.Bijective ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom := by
    rw [happ]
    exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  set ρ := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom
  let φ : k →ₗ[k] (ModuleCat.restrictScalars ρ).obj
      ((SheafOfModules.evaluation X.ringCatSheaf (Opposite.op (⊤ : X.Opens))).obj
        (SheafOfModules.unit X.ringCatSheaf)) :=
    { toFun := fun a => ρ a
      map_add' := fun a b => map_add ρ a b
      map_smul' := fun a b => map_mul ρ a b }
  rw [(cohomologyOverFieldZeroIsoEvaluation k f
      (SheafOfModules.unit X.ringCatSheaf)).toLinearEquiv.finrank_eq,
    ← (LinearEquiv.ofBijective φ hρ).finrank_eq, Module.finrank_self]

end AlgebraicGeometry

end
