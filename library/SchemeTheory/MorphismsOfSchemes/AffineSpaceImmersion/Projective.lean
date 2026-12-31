/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineSpaceImmersion/Projective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.ProjectiveSpaceImmersion
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveChart.Basic
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace

/-!
# Affine space as a chart of projective space

Each standard open `D₊(Tᵢ)` of `ℙᴺ_S` is `𝔸ᴺ_S`.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpace.standardChart`: the standard open `D₊(Tᵢ)` of `ℙᴺ_ℤ`.
* `AlgebraicGeometry.ProjectiveSpace.standardChartIso`: the isomorphism `Spec ℤ[Y₁, …, Y_N] ≅
  D₊(Tᵢ)`.
* `AlgebraicGeometry.ProjectiveSpace.fromAffineSpace`: the open immersion `𝔸ᴺ_S ⟶ ℙᴺ_S` over `S`.

## Main results

* `AlgebraicGeometry.ProjectiveSpace.isPullback_fromAffineSpace`: it is the base change of the chart
  of `ℙᴺ_ℤ`.
* `AlgebraicGeometry.ProjectiveSpace.opensRange_fromAffineSpaceZ`: the image of the chart is
  `D₊(Tᵢ)`.

## References

* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjectiveSpace

/-- The standard open `D₊(Tᵢ)` of projective `N`-space over the integers. -/
def standardChart (N : ℕ) (i : Fin (N + 1)) : (ProjectiveSpaceZ.{u} N).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (ULift.{u} ℤ))
    (MvPolynomial.X i)

/-- The standard open `D₊(Tᵢ)` of `ℙᴺ_ℤ` is `Spec ℤ[Y₁, …, Y_N]`. -/
def standardChartIso (N : ℕ) (i : Fin (N + 1)) :
    Spec (.of (MvPolynomial (ULift.{u} (Fin N)) (ULift.{u} ℤ))) ≅
      (standardChart.{u} N i).toScheme :=
  (AffineSpace.SpecIso (ULift.{u} (Fin N)) (.of (ULift.{u} ℤ))).symm ≪≫
    (DCAG.ProjectiveChart.chartIsoAffineSpace (ULift.{u} ℤ) N i Equiv.ulift).symm

/-- The morphism `Spec ℤ[Y₁, …, Y_N] ⟶ ℙᴺ_ℤ` onto the standard open `D₊(Tᵢ)`. -/
def fromAffineSpaceZ (N : ℕ) (i : Fin (N + 1)) :
    Spec (.of (MvPolynomial (ULift.{u} (Fin N)) (ULift.{u} ℤ))) ⟶ ProjectiveSpaceZ.{u} N :=
  (standardChartIso.{u} N i).hom ≫ (standardChart.{u} N i).ι

/-- The morphism `fromAffineSpaceZ N i` is an open immersion. -/
instance isOpenImmersion_fromAffineSpaceZ (N : ℕ) (i : Fin (N + 1)) :
    IsOpenImmersion (fromAffineSpaceZ.{u} N i) := by
  have : IsOpenImmersion (standardChartIso.{u} N i).hom := IsOpenImmersion.of_isIso _
  change IsOpenImmersion ((standardChartIso.{u} N i).hom ≫ (standardChart.{u} N i).ι)
  infer_instance

/-- The image of `fromAffineSpaceZ N i` is `D₊(Tᵢ)`. -/
theorem opensRange_fromAffineSpaceZ (N : ℕ) (i : Fin (N + 1)) :
    (fromAffineSpaceZ.{u} N i).opensRange = standardChart.{u} N i :=
  (Scheme.Hom.opensRange_comp_of_isIso (standardChartIso.{u} N i).hom
    (standardChart.{u} N i).ι).trans (Scheme.Opens.opensRange_ι _)

/-- The morphism `𝔸ᴺ_S ⟶ ℙᴺ_S` onto the standard open `D₊(Tᵢ)`. -/
def fromAffineSpace (N : ℕ) (i : Fin (N + 1)) (S : Scheme.{u}) :
    AffineSpace (ULift.{u} (Fin N)) S ⟶ ProjectiveSpace N S :=
  pullback.lift (AffineSpace (ULift.{u} (Fin N)) S ↘ S)
    (AffineSpace.toSpecMvPoly (ULift.{u} (Fin N)) S ≫ fromAffineSpaceZ.{u} N i)
    (terminal.hom_ext _ _)

/-- The morphism `fromAffineSpace N i S` is a morphism over `S`. -/
@[reassoc (attr := simp)]
theorem fromAffineSpace_over (N : ℕ) (i : Fin (N + 1)) (S : Scheme.{u}) :
    fromAffineSpace.{u} N i S ≫ (ProjectiveSpace N S ↘ S) =
      AffineSpace (ULift.{u} (Fin N)) S ↘ S :=
  pullback.lift_fst _ _ _

/-- The morphism `fromAffineSpace N i S` lies over `fromAffineSpaceZ N i`. -/
@[reassoc (attr := simp)]
theorem fromAffineSpace_toProjectiveSpaceZ (N : ℕ) (i : Fin (N + 1)) (S : Scheme.{u}) :
    fromAffineSpace.{u} N i S ≫ toProjectiveSpaceZ N S =
      AffineSpace.toSpecMvPoly (ULift.{u} (Fin N)) S ≫ fromAffineSpaceZ.{u} N i :=
  pullback.lift_snd _ _ _

/-- The square of `𝔸ᴺ_S ⟶ ℙᴺ_S` and `𝔸ᴺ_ℤ ⟶ ℙᴺ_ℤ` is cartesian. -/
theorem isPullback_fromAffineSpace (N : ℕ) (i : Fin (N + 1)) (S : Scheme.{u}) :
    IsPullback (fromAffineSpace.{u} N i S) (AffineSpace.toSpecMvPoly (ULift.{u} (Fin N)) S)
      (toProjectiveSpaceZ N S) (fromAffineSpaceZ.{u} N i) := by
  refine IsPullback.of_right (h₁₂ := ProjectiveSpace N S ↘ S) ?_
    (fromAffineSpace_toProjectiveSpaceZ N i S)
    (IsPullback.of_hasPullback (terminal.from S) (terminal.from (ProjectiveSpaceZ.{u} N)))
  rw [fromAffineSpace_over N i S,
    show fromAffineSpaceZ.{u} N i ≫ terminal.from (ProjectiveSpaceZ.{u} N) =
      terminal.from (Spec (.of (MvPolynomial (ULift.{u} (Fin N)) (ULift.{u} ℤ)))) from
      terminal.hom_ext _ _]
  exact IsPullback.of_hasPullback (terminal.from S)
    (terminal.from (Spec (.of (MvPolynomial (ULift.{u} (Fin N)) (ULift.{u} ℤ)))))

/-- The morphism `fromAffineSpace N i S` is an open immersion. -/
instance isOpenImmersion_fromAffineSpace (N : ℕ) (i : Fin (N + 1)) (S : Scheme.{u}) :
    IsOpenImmersion (fromAffineSpace.{u} N i S) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (isPullback_fromAffineSpace N i S).flip
    inferInstance

end ProjectiveSpace

end AlgebraicGeometry

end
