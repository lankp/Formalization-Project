/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.Divisors.TwistedSheaf.DifferenceSequences
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessDevissage.Basic
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.TwistTransport
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Comparison
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
public import SchemeTheory.LimitsOfSchemes.FlatImageSystem
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage

/-!
# The comparison map of twists for a coefficient extension, on standard opens

Let `S` be a commutative ring. The inverse image of the twisting sheaf of `Proj ℤ[T₀, …, Tₙ]` on
`Proj S[T₀, …, Tₙ]` is the twisting sheaf if the comparison map is an isomorphism. It is one if its
restrictions to the standard opens `D₊(ψ f)`, with `f` homogeneous of positive degree, are.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartLocality.hasPolyTwistTransport_of_isIso_twistMap`: The inverse
  image of the twisting sheaf of the integral model is the twisting sheaf of `Proj S[T₀, …, Tₙ]` if
  the comparison map is an isomorphism in every degree.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousIdeal
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjPolyChart (integralCoeffHom)

namespace DCAG.AlgebraicGeometry.TwistChartLocality

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-! ### The transport of the twists -/

section Transport

open DCAG.ProjectiveCohomology

variable (S : Type u) [CommRing S] (n : ℕ)

/-- The inverse image of the twisting sheaf of the integral model is the twisting sheaf of `Proj
S[T₀, …, Tₙ]` if the comparison map is an isomorphism in every degree. -/
theorem hasPolyTwistTransport_of_isIso_twistMap
    (h : ∀ d : ℤ, IsIso (DCAG.ProjTwistComparison.twistMap
      (polyGradedMap (Fin (n + 1)) (integralCoeffHom S))
      (irrelevant_le_map_polyGradedMap (Fin (n + 1)) (integralCoeffHom S)) d)) :
    HasPolyTwistTransport S n := by
  refine fun d ↦ ⟨@asIso _ _ _ _ _ (h d)⟩

end Transport

end DCAG.AlgebraicGeometry.TwistChartLocality
