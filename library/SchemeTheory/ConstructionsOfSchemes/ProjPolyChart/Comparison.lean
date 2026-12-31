/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjPolyChart/Comparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.MapDomain
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistChain.MY

/-!
# Comparing the base-change and polynomial models of projective space

Projective `n`-space over a ring `R` is the base change of the integral model `Proj (ULift ℤ)[T₀, …,
Tₙ]` along `Spec R ⟶ Spec ℤ`. There is a canonical morphism from `Proj R[T₀, …, Tₙ]` to it.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjPolyChart.coordinateProjMap`: The morphism of polynomial projective
  spectra induced by a coefficient homomorphism, when its Tag 01MY domain of definition is all of
  `Proj R[T]`.
* `DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff`: The structure morphism `Proj R[T] ⟶ Spec
  R`, through the degree-zero part of the total-degree grading.
* `DCAG.AlgebraicGeometry.ProjPolyChart.projCompare`: The canonical comparison of the two models of
  projective `n`-space over `R`, from the polynomial model to the base-change model: the pullback
  lift of the structure morphism and of the morphism to the integral model induced by the canonical
  coefficient homomorphism.
* `DCAG.AlgebraicGeometry.ProjPolyChart.PolynomialComparison`: A comparison of the two models of
  projective `n`-space over `R`: a homomorphism of graded rings that preserves the coordinates and
  induces a morphism defined everywhere, and an isomorphism of the two models that commutes with the
  projection to the integral model and with the structure morphism to `Spec R`.

## Main results

* `DCAG.AlgebraicGeometry.ProjPolyChart.projCompare_fst` and
  `DCAG.AlgebraicGeometry.ProjPolyChart.projCompare_snd`: the comparison commutes with both
  projections.
* `DCAG.AlgebraicGeometry.ProjPolyChart.polynomialComparisonOfIsIso`: The comparison of the two
  models of projective space, if the canonical morphism `projCompare` is an isomorphism.

## References

* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 03GL](https://stacks.math.columbia.edu/tag/03GL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

namespace DCAG.AlgebraicGeometry.ProjPolyChart

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The morphism of polynomial projective spectra induced by a coefficient homomorphism, when
its Tag 01MY domain of definition is all of `Proj R[T]`. -/
def coordinateProjMap
    (ψ : polyGrading (ULift.{u} ℤ) n →+*ᵍ polyGrading R n)
    (hdom : DCAG.AlgebraicGeometry.ProjShared.mapDomain
      (polyGrading (ULift.{u} ℤ) n) (polyGrading R n) ψ = ⊤) :
    AlgebraicGeometry.Proj (polyGrading R n) ⟶
      AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n :=
  (Scheme.topIso _).inv ≫ (Scheme.isoOfEq _ hdom.symm).hom ≫
    DCAG.AlgebraicGeometry.ProjTwistChain.mapHom
      (polyGrading (ULift.{u} ℤ) n) (polyGrading R n) ψ

/-- The structure morphism `Proj R[T] ⟶ Spec R`, through the degree-zero part of the
total-degree grading. -/
def projToSpecCoeff :
    AlgebraicGeometry.Proj (polyGrading R n) ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (polyGrading R n) ≫
    Spec.map (CommRingCat.ofHom ((GradedRing.projZeroRingHom' (polyGrading R n)).comp
      (algebraMap R (MvPolynomial (Fin (n + 1)) R))))

/-- The canonical comparison of the two models of projective `n`-space over `R`, from the polynomial
model to the base-change model: the pullback lift of the structure morphism and of the morphism to
the integral model induced by the canonical coefficient homomorphism. -/
def projCompare :
    AlgebraicGeometry.Proj (polyGrading R n) ⟶
      AlgebraicGeometry.projectiveSpaceOverRing.{u} n (CommRingCat.of R) :=
  pullback.lift (projToSpecCoeff R n)
    (coordinateProjMap R n (integralGradedHom R n) (mapDomain_integralGradedHom_eq_top R n))
    (terminal.hom_ext _ _)

/-- The comparison morphism followed by the first pullback projection is the structure morphism
`projToSpecCoeff R n`. -/
@[simp] theorem projCompare_fst :
    projCompare R n ≫ pullback.fst _ _ = projToSpecCoeff R n :=
  pullback.lift_fst _ _ _

/-- The comparison morphism followed by the second pullback projection is the morphism to the
integral model induced by `integralGradedHom R n`. -/
@[simp] theorem projCompare_snd :
    projCompare R n ≫ pullback.snd _ _ =
      coordinateProjMap R n (integralGradedHom R n)
        (mapDomain_integralGradedHom_eq_top R n) :=
  pullback.lift_snd _ _ _

/-- A comparison of the two models of projective `n`-space over `R`: a homomorphism of graded rings
that preserves the coordinates and induces a morphism defined everywhere, and an isomorphism of the
two models that commutes with the projection to the integral model and with the structure morphism
to `Spec R`. -/
structure PolynomialComparison where
  /-- The coefficient homomorphism, as a homomorphism of graded rings. -/
  coordinateMap : polyGrading (ULift.{u} ℤ) n →+*ᵍ polyGrading R n
  /-- On polynomials the coefficient homomorphism is the canonical coefficient map: it
  preserves each named homogeneous coordinate. -/
  coordinateMap_apply : ∀ F : MvPolynomial (Fin (n + 1)) (ULift.{u} ℤ),
    coordinateMap F = MvPolynomial.map ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom) F
  /-- The induced morphism is defined on all of `Proj R[T]`. -/
  domain_eq_top : DCAG.AlgebraicGeometry.ProjShared.mapDomain
    (polyGrading (ULift.{u} ℤ) n) (polyGrading R n) coordinateMap = ⊤
  /-- The comparison isomorphism, from the base-change model to the polynomial model. -/
  iso : AlgebraicGeometry.projectiveSpaceOverRing n (CommRingCat.of R) ≅
    AlgebraicGeometry.Proj (polyGrading R n)
  /-- The isomorphism commutes with the projection to the integral model. -/
  toIntegral : iso.hom ≫ coordinateProjMap R n coordinateMap domain_eq_top =
    AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse n (Spec (CommRingCat.of R))
  /-- The isomorphism commutes with the structure morphism to `Spec R`. -/
  toBase : iso.hom ≫ Proj.toSpecZero (polyGrading R n) ≫
      Spec.map (CommRingCat.ofHom ((GradedRing.projZeroRingHom' (polyGrading R n)).comp
        (algebraMap R (MvPolynomial (Fin (n + 1)) R)))) = pullback.fst _ _

/-- The comparison of the two models of projective space, if the canonical morphism `projCompare` is
an isomorphism. -/
def polynomialComparisonOfIsIso [IsIso (projCompare R n)] :
    PolynomialComparison R n where
  coordinateMap := integralGradedHom R n
  coordinateMap_apply _ := rfl
  domain_eq_top := mapDomain_integralGradedHom_eq_top R n
  iso := (asIso (projCompare R n)).symm
  toIntegral := by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, projCompare_snd]
  toBase := by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq]
    exact (projCompare_fst R n).symm

end DCAG.AlgebraicGeometry.ProjPolyChart
