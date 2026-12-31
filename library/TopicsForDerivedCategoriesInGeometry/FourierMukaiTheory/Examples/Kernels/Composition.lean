/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Openness.Setup
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Convolution
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Diagonal
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# Non-vacuity of GL26 Lemmas 2.25 and 2.26 over algebraic spaces

The hypotheses of GL26's Lemma 2.25 (`lem:funct_on_kernel`,
`nonempty_transformOver_diagKernel_iso_of_isProper`: `f` proper) and Lemma 2.26 (`lem:convolution`,
`nonempty_transformOver_comp_iso_convolution_of_isProper`: `f₁` proper and flat, `f₂` proper,
kernels in `D_qc`) are met by the identity of the base space `S` (an affine locally Noetherian
scheme, e.g. `Spec k`) with zero kernels, by `setup_hypotheses_satisfiable`
(`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/Openness/Setup.lean`) and
`dqc_of_isZero`; the objects of `D_qc` at which the
isomorphisms are evaluated include the zero object and `𝒪_Y` (`dqc_structureObj`).  So both lemmas
apply (`nonempty_transformOver_diagKernel_iso_nonVacuity`,
`nonempty_transformOver_comp_iso_convolution_nonVacuity`).

## Main results

* `DCAG.Examples.nonempty_transformOver_diagKernel_iso_nonVacuity`: Lemma 2.25 applies:
  for the identity of the base space (Noetherian, proper, flat), `Φ_{RΔ_*𝒪} ≅ id` on `D_qc`.
* `DCAG.Examples.nonempty_transformOver_comp_iso_convolution_nonVacuity`: Lemma 2.26
  applies: for `f₁ = f₂ = f₃ = 𝟙` on the base space and zero kernels.

## References

* [GL26] Lemma 2.25.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples

open DCAG.IntegralTransform

open DCAG.AlgebraicSpace

open DCAG.BaseChange DCAG.Openness

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Lemma 2.25 applies**: for the identity of the base space (Noetherian, proper, flat),
`Φ_{RΔ_*𝒪} ≅ id` on `D_qc`. -/
theorem nonempty_transformOver_diagKernel_iso_nonVacuity
    [IsAffine S] [IsLocallyNoetherian S] :
    Nonempty ((Dqc (AlgebraicSpace.baseSpace B S hS)).ι ⋙
        transformOver (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 _)
          (diagKernel (𝟙 (AlgebraicSpace.baseSpace B S hS))) ≅
      (Dqc (AlgebraicSpace.baseSpace B S hS)).ι) :=
  let h := setup_hypotheses_satisfiable B S hS
  nonempty_transformOver_diagKernel_iso_of_isProper (𝟙 _) h.2.1

/-- **Lemma 2.26 applies**: for `f₁ = f₂ = f₃ = 𝟙` on the base space and zero kernels. -/
theorem nonempty_transformOver_comp_iso_convolution_nonVacuity
    [IsAffine S] [IsLocallyNoetherian S] :
    let X := AlgebraicSpace.baseSpace B S hS
    Nonempty ((Dqc X).ι ⋙ transformOver (𝟙 X) (𝟙 X) (zeroObj (pullback (𝟙 X) (𝟙 X))) ⋙
        transformOver (𝟙 X) (𝟙 X) (zeroObj (pullback (𝟙 X) (𝟙 X))) ≅
      (Dqc X).ι ⋙ transformOver (𝟙 X) (𝟙 X) (convolution (𝟙 X) (𝟙 X) (𝟙 X)
        (zeroObj (pullback (𝟙 X) (𝟙 X))) (zeroObj (pullback (𝟙 X) (𝟙 X))))) :=
  let h := setup_hypotheses_satisfiable B S hS
  nonempty_transformOver_comp_iso_convolution_of_isProper (f₁ := 𝟙 _) (f₂ := 𝟙 _) (f₃ := 𝟙 _)
    h.2.1 h.2.2.1 h.2.1
    (dqc_of_isZero (isZero_zeroObj _)) (dqc_of_isZero (isZero_zeroObj _))

end DCAG.Examples
