/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjBaseChange/IsIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.ConstructionsOfSchemes.ProjBaseChange.Chart
public import SchemeTheory.ConstructionsOfSchemes.ProjBaseChange.Generic
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Comparison
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover

/-!
# `Proj R[T₀, …, Tₙ]` is the base change of the integral model

The canonical morphism `DCAG.AlgebraicGeometry.ProjPolyChart.projCompare` from `Proj R[T₀, …, Tₙ]`
to projective `n`-space `ℙⁿ_R` over a commutative ring `R` is an isomorphism.

## Main results

* `DCAG.AlgebraicGeometry.ProjBaseChange.isIso_projCompare`: The canonical morphism from `Proj R[T₀,
  …, Tₙ]` to the base change of `Proj (ULift ℤ)[T₀, …, Tₙ]` along `Spec R ⟶ Spec ℤ` is an
  isomorphism.
* `DCAG.AlgebraicGeometry.ProjBaseChange.polynomialComparison`: The coordinate-pinned comparison of
  the two models of projective `n`-space.

## References

* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 03GL](https://stacks.math.columbia.edu/tag/03GL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HomogeneousIdeal HomogeneousLocalization
open DCAG.AlgebraicGeometry.ProjPolyChart

namespace DCAG.AlgebraicGeometry.ProjBaseChange

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R] (n : ℕ)

/-! ### The projection to the integral model -/

/-- The irrelevant ideal of `R[T₀, …, Tₙ]` lies in the image of that of `(ULift ℤ)[T₀, …, Tₙ]`. -/
theorem irrelevant_le_map_integralGradedHom :
    HomogeneousIdeal.irrelevant (polyGrading R n) ≤
      (HomogeneousIdeal.irrelevant (polyGrading (ULift.{u} ℤ) n)).map (integralGradedHom R n) :=
  irrelevant_le_map_coeffGradedHom (ULift.{u} ℤ) n (integralCoeffHom R)

/-- The projection to the integral model is `AlgebraicGeometry.Proj.map` of the homomorphism of
coefficients. -/
theorem coordinateProjMap_eq_projMap :
    coordinateProjMap R n (integralGradedHom R n) (mapDomain_integralGradedHom_eq_top R n) =
      AlgebraicGeometry.Proj.map (integralGradedHom R n)
        (irrelevant_le_map_integralGradedHom R n) :=
  mapHom_eq_projMap (polyGrading (ULift.{u} ℤ) n) (polyGrading R n) (integralGradedHom R n)
    (irrelevant_le_map_integralGradedHom R n) (mapDomain_integralGradedHom_eq_top R n)

/-! ### The standard chart of the integral model -/

/-- The standard affine chart `D₊(Tᵢ)` of the integral model of projective `n`-space, typed as a
morphism into `AlgebraicGeometry.projectiveSpaceAtUniverse`. -/
def integralChart (i : Fin (n + 1)) :
    Spec (CommRingCat.of (Away (polyGrading (ULift.{u} ℤ) n) (MvPolynomial.X i))) ⟶
      AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n :=
  AlgebraicGeometry.Proj.awayι (polyGrading (ULift.{u} ℤ) n) (MvPolynomial.X i)
    (X_mem_one (ULift.{u} ℤ) n i) Nat.one_pos

/-- The standard chart of the integral model is an open immersion. -/
instance isOpenImmersion_integralChart (i : Fin (n + 1)) :
    IsOpenImmersion (integralChart.{u} n i) := by
  change IsOpenImmersion (AlgebraicGeometry.Proj.awayι (polyGrading (ULift.{u} ℤ) n)
    (MvPolynomial.X i) (X_mem_one (ULift.{u} ℤ) n i) Nat.one_pos)
  infer_instance

/-- The standard chart of the integral model has image the standard open `D₊(Tᵢ)`. -/
theorem opensRange_integralChart (i : Fin (n + 1)) :
    (integralChart.{u} n i).opensRange =
      AlgebraicGeometry.Proj.basicOpen (polyGrading (ULift.{u} ℤ) n) (MvPolynomial.X i) :=
  AlgebraicGeometry.Proj.opensRange_awayι (polyGrading (ULift.{u} ℤ) n) (MvPolynomial.X i)
    (X_mem_one (ULift.{u} ℤ) n i) Nat.one_pos

/-! ### The structure morphism on a standard chart -/

/-- On the standard chart `D₊(Tᵢ)` the structure morphism of `Proj R[T]` is given by the inclusion
`R → R[T]_{(Tᵢ)}`. -/
theorem awayι_comp_projToSpecCoeff (i : Fin (n + 1)) :
    AlgebraicGeometry.Proj.awayι (polyGrading R n) (MvPolynomial.X i)
        (X_mem_one R n i) Nat.one_pos ≫ projToSpecCoeff R n =
      Spec.map (CommRingCat.ofHom (coeffToAway R n i)) := by
  have hz : ∀ r : R, (GradedRing.projZeroRingHom' (polyGrading R n))
      (algebraMap R (MvPolynomial (Fin (n + 1)) R) r) = algebraMap R (polyGrading R n 0) r :=
    fun r ↦ by
      have h := GradedRing.projZeroRingHom'_apply_coe (polyGrading R n)
        (algebraMap R (polyGrading R n 0) r)
      rwa [SetLike.GradeZero.coe_algebraMap] at h
  have key : (HomogeneousLocalization.fromZeroRingHom (polyGrading R n)
        (Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R))).comp
        ((GradedRing.projZeroRingHom' (polyGrading R n)).comp
          (algebraMap R (MvPolynomial (Fin (n + 1)) R))) = coeffToAway R n i := by
    refine RingHom.ext fun r ↦ ?_
    exact congrArg (HomogeneousLocalization.fromZeroRingHom (polyGrading R n)
      (Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R))) (hz r)
  rw [projToSpecCoeff, ← Category.assoc, AlgebraicGeometry.Proj.awayι_toSpecZero,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, key]

/-! ### The comparison is an isomorphism -/

/-- The standard chart of `Proj R[T₀, …, Tₙ]` is the product of `Spec R` with the standard chart of
the integral model. -/
theorem isPullback_awayι_comp_projToSpecCoeff (i : Fin (n + 1)) :
    IsPullback (Spec.map (CommRingCat.ofHom (coeffToAway R n i)))
      (Spec.map (CommRingCat.ofHom (chartBaseChange (ULift.{u} ℤ) n (integralCoeffHom R) i)))
      (terminal.from (Spec (CommRingCat.of R)))
      (terminal.from (Spec (CommRingCat.of
        (Away (polyGrading (ULift.{u} ℤ) n) (MvPolynomial.X i))))) := by
  have : IsIso (terminal.from (Spec (CommRingCat.of (ULift.{u} ℤ)))) :=
    isIso_of_isTerminal AlgebraicGeometry.specULiftZIsTerminal terminalIsTerminal _
  have h := (AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _
      (isPushout_chartBaseChange (integralCoeffHom R) n i)).paste_horiz
    (IsPullback.of_horiz_isIso (show CommSq (𝟙 (Spec (CommRingCat.of R)))
      (Spec.map (CommRingCat.ofHom (integralCoeffHom R))) (terminal.from _)
      (terminal.from (Spec (CommRingCat.of (ULift.{u} ℤ)))) from ⟨terminal.hom_ext _ _⟩))
  rwa [Category.comp_id, terminal.hom_ext (_ ≫ terminal.from _) (terminal.from _)] at h

/-- The standard chart of `Proj R[T₀, …, Tₙ]` is the inverse image of the standard chart of the
integral model. -/
theorem isPullback_awayι_coordinateProjMap (i : Fin (n + 1)) :
    IsPullback (AlgebraicGeometry.Proj.awayι (polyGrading R n) (MvPolynomial.X i)
        (X_mem_one R n i) Nat.one_pos)
      (Spec.map (CommRingCat.ofHom (chartBaseChange (ULift.{u} ℤ) n (integralCoeffHom R) i)))
      (coordinateProjMap R n (integralGradedHom R n) (mapDomain_integralGradedHom_eq_top R n))
      (integralChart n i) := by
  rw [coordinateProjMap_eq_projMap]
  exact isPullback_awayι_projMap (polyGrading (ULift.{u} ℤ) n) (polyGrading R n)
    (integralGradedHom R n) (irrelevant_le_map_integralGradedHom R n) Nat.one_pos
    (X_mem_one (ULift.{u} ℤ) n i) (X_mem_one R n i) (by simp)
    (chartBaseChange (ULift.{u} ℤ) n (integralCoeffHom R) i)
    fun k a ha ha' ↦ chartBaseChange_mk (ULift.{u} ℤ) n (integralCoeffHom R) i k a ha ha'

/-- The image in the base change of the standard chart of `Proj R[T₀, …, Tₙ]` is the inverse image
of the standard chart of the integral model. -/
theorem isPullback_awayι_comp_projCompare (i : Fin (n + 1)) :
    IsPullback (AlgebraicGeometry.Proj.awayι (polyGrading R n) (MvPolynomial.X i)
        (X_mem_one R n i) Nat.one_pos ≫ projCompare R n)
      (Spec.map (CommRingCat.ofHom (chartBaseChange (ULift.{u} ℤ) n (integralCoeffHom R) i)))
      (pullback.snd (terminal.from (Spec (CommRingCat.of R)))
        (terminal.from (AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n)))
      (integralChart n i) := by
  refine IsPullback.of_right (h₁₂ := pullback.fst _ _) ?_ ?_ (IsPullback.of_hasPullback _ _)
  · rw [Category.assoc, projCompare_fst, awayι_comp_projToSpecCoeff, terminal.comp_from]
    exact isPullback_awayι_comp_projToSpecCoeff R n i
  · rw [Category.assoc, projCompare_snd]
    exact (isPullback_awayι_coordinateProjMap R n i).w

/-- The canonical morphism from `Proj R[T₀, …, Tₙ]` to the base change of `Proj (ULift ℤ)[T₀, …,
Tₙ]` along `Spec R ⟶ Spec ℤ` is an isomorphism. -/
instance isIso_projCompare : IsIso (projCompare R n) := by
  let V (i : Fin (n + 1)) :=
    pullback.snd (terminal.from (Spec (CommRingCat.of R)))
      (terminal.from (AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n)) ⁻¹ᵁ
        AlgebraicGeometry.Proj.basicOpen (polyGrading (ULift.{u} ℤ) n) (MvPolynomial.X i)
  refine isIso_of_isPullback_cover (projCompare R n) V (Scheme.Hom.iSup_preimage_eq_top _
      (DCAG.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top (ULift.{u} ℤ) n)) _ _
    (fun i ↦ MorphismProperty.of_isPullback (isPullback_awayι_comp_projCompare R n i).flip
      (isOpenImmersion_integralChart n i)) (fun i ↦ ?_) _
    (fun i ↦ AlgebraicGeometry.Proj.awayι (polyGrading R n) (MvPolynomial.X i)
      (X_mem_one R n i) Nat.one_pos)
    (fun _ ↦ 𝟙 _) (fun i ↦ ?_) fun _ ↦ inferInstance
  · have h := Scheme.image_preimage_eq_of_isPullback (isPullback_awayι_comp_projCompare R n i).flip
      Set.univ
    rw [Set.preimage_univ, Set.image_univ, Set.image_univ] at h
    rw [h, ← Scheme.Hom.coe_opensRange, opensRange_integralChart]
    exact (Scheme.Hom.coe_preimage _).symm
  · refine IsPullback.of_bot ?_ (Category.id_comp _).symm
      (isPullback_awayι_comp_projCompare R n i)
    rw [Category.id_comp, projCompare_snd]
    exact isPullback_awayι_coordinateProjMap R n i

/-- The coordinate-pinned comparison of the two models of projective `n`-space. -/
def polynomialComparison : PolynomialComparison R n :=
  polynomialComparisonOfIsIso R n

end DCAG.AlgebraicGeometry.ProjBaseChange
