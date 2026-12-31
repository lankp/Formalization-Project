/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Picard/CurveChowZeroDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.CommutativeAlgebra.Blowup.Affine
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.KGroup
public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import Preliminaries.SheavesOfModules.StalkTensor
public import SchemeTheory.AlgebraicCurves.GenusCurve.RationalPointDegree
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissageGlue.Basic
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.PicardSchemesOfCurves.Degree.Curve
public import SchemeTheory.PropertiesOfSchemes.UnitStalk
public import SchemeTheory.RelativeCycles.ModuleFamily
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import SchemeTheory.Varieties.Curve.PullbackDegree
public import SchemeTheory.Varieties.LiftInvertible.DisjointCover

/-!
# The degree of a rational point on the Picard group

Let $X$ be a scheme that is proper and smooth of relative dimension one over a field $k$, with
$\dim_k H^0(X, \mathcal{O}_X) = 1$, and let $x$ be a rational point of $X$.  Then the class of
$\mathcal{O}_X(x)$ in $\operatorname{Pic}(X)$ has degree one.

## Main results

* `AlgebraicGeometry.invertibleCurveDegreeHom_divisorPicardClass_point`: $\deg \mathcal{O}_X(x) =
  1$.

## References

* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 0AYY](https://stacks.math.columbia.edu/tag/0AYY)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-- Let $X$ be proper and smooth of relative dimension one over a field $k$ with $\dim_k H^0(X,
\mathcal{O}_X) = 1$, and let $x$ be a rational point.  The class of $\mathcal{O}_X(x)$ in
$\operatorname{Pic}(X)$ has degree one. -/
theorem invertibleCurveDegreeHom_divisorPicardClass_point [SmoothOfRelativeDimension 1 f]
    (hdim : topologicalKrullDim X ≤ 1)
    (h0 : Module.finrank k (structureSheafCohomology f 0) = 1)
    (x : Spec (.of k) ⟶ X) (hx : x ≫ f = 𝟙 _) :
    haveI := isEffectiveCartierDivisor_of_section f h0 x hx
    invertibleCurveDegreeHom k f hdim (DCAG.Divisors.picardClass
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨{x (IsLocalRing.closedPoint k)}, isClosed_singleton_of_section f x hx⟩ : Closeds X))) =
      1 := by
  have := isEffectiveCartierDivisor_of_section f h0 x hx
  rw [invertibleCurveDegreeHom_picardClass k f hdim (DCAG.Divisors.invertibleSheaf' _)
    (DCAG.Divisors.isInvertible_invertibleSheaf_picard _)]
  exact divisorInvertibleDegree_vanishingIdeal_of_section f h0 x hx

end AlgebraicGeometry

end
