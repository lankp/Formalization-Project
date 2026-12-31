/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjModelStructureMap/TwistTransport.lean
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
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.TensorExact
public import SchemeTheory.CohomologyOfSchemes.ProjTwistFunctor.Projective
public import SchemeTheory.ConstructionsOfSchemes.ProjModelStructureMap.CoefficientBaseChangeCartesian

/-!
# The twists on the two models of projective space

Let `S` be a commutative ring. The inverse image of the twisting sheaf `𝒪(d)` of `ℙⁿ_S` along the
isomorphism `DCAG.ProjectiveCohomology.projModelIso` is that of the integral `𝒪(d)` along `Proj
S[T₀, …, Tₙ] ⟶ Proj ℤ[T₀, …, Tₙ]`. An isomorphism of the latter with the twisting sheaf of `Proj
S[T₀, …, Tₙ]` gives one of the two sheaves `𝒪(d)`.

## Main definitions

* `DCAG.ProjectiveCohomology.HasPolyTwistTransport`: In every degree, the inverse image along
  `DCAG.ProjectiveCohomology.projModelMap` of the twisting sheaf of the integral model is isomorphic
  to the twisting sheaf of `Proj S[T₀, …, Tₙ]`.

## Main results

* `DCAG.ProjectiveCohomology.nonempty_projectiveTwistingSheaf_iso_pullback_projModelIso_inv`: The
  two models' `𝒪(d)` correspond under the comparison of models, given the transport along
  `DCAG.ProjectiveCohomology.projModelMap` in the degree concerned.

## References

* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.ProjPolyChart (integralCoeffHom)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveCohomology

variable (S : Type u) [CommRing S] (n : ℕ)

/-- The inverse of the isomorphism of the two models, followed by
`DCAG.ProjectiveCohomology.projModelMap`, is the projection to the integral model. -/
theorem projModelIso_inv_comp_projModelMap :
    (projModelIso S n).inv ≫ projModelMap n (integralCoeffHom S) =
      AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse n (Spec (CommRingCat.of S)) := by
  have h : (projModelIso S n).inv ≫ ((projModelIso S n).hom ≫
      AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse n
        (Spec (CommRingCat.of S))) =
      AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse n (Spec (CommRingCat.of S)) :=
    Iso.inv_hom_id_assoc _ _
  exact Eq.trans (congrArg (fun t ↦ (projModelIso S n).inv ≫ t)
    (projModelIso_hom_toIntegralAtUniverse S n).symm) h

/-- In every degree, the inverse image along `DCAG.ProjectiveCohomology.projModelMap` of the
twisting sheaf of the integral model is isomorphic to the twisting sheaf of `Proj S[T₀, …, Tₙ]`. -/
def HasPolyTwistTransport : Prop :=
  ∀ d : ℤ, Nonempty ((Scheme.Modules.pullback (projModelMap n (integralCoeffHom S))).obj
      (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading (ULift.{u} ℤ) n) d) ≅
    ProjectiveSpectrum.Proj.twistingSheaf (polyGrading S n) d)

/-- The two models' `𝒪(d)` correspond under the comparison of models, given the transport along
`DCAG.ProjectiveCohomology.projModelMap` in the degree concerned. -/
theorem nonempty_projectiveTwistingSheaf_iso_pullback_projModelIso_inv (d : ℤ)
    (h : Nonempty ((Scheme.Modules.pullback (projModelMap n (integralCoeffHom S))).obj
        (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading (ULift.{u} ℤ) n) d) ≅
      ProjectiveSpectrum.Proj.twistingSheaf (polyGrading S n) d)) :
    Nonempty (DCAG.AlgebraicGeometry.ProjTwistFunctor.projectiveTwistingSheaf (R := S) n d ≅
      (Scheme.Modules.pullback (projModelIso S n).inv).obj
        (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading S n) d)) := by
  obtain ⟨e⟩ := h
  refine ⟨Iso.symm (((Scheme.Modules.pullback (projModelIso S n).inv).mapIso e.symm) ≪≫ ?_)⟩
  exact (Scheme.Modules.pullbackComp (projModelIso S n).inv
      (projModelMap n (integralCoeffHom S))).app _ ≪≫
    (Scheme.Modules.pullbackCongr (projModelIso_inv_comp_projModelMap S n)).app _

end DCAG.ProjectiveCohomology
