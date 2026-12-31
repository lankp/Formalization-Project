/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreChartProduct/Ring.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.SegreChartRing
public import SchemeTheory.ConstructionsOfSchemes.SegreProjection.Substitution

/-!
# The chart ring of the Segre product as a tensor product

The homogeneous localisation of the Segre product at `x_i y_j`, in degree zero, is the tensor
product over `R` of those of the two polynomial rings at `x_i` and at `y_j`, with the maps induced
by the two substitutions.

## Main definitions

* `DCAG.AlgebraicGeometry.SegreChartProduct.awayCongr`: For `f = g` in a graded ring, the
  isomorphism of the degree-zero homogeneous localisations at `f` and at `g`.
* `DCAG.AlgebraicGeometry.SegreChartProduct.chartMapLeft` and
  `DCAG.AlgebraicGeometry.SegreChartProduct.chartMapRight`: the maps `R[x]_{(x_i)} → S_{(x_i y_j)}`
  and `R[y]_{(y_j)} → S_{(x_i y_j)}`.

## Main results

* `DCAG.AlgebraicGeometry.SegreChartProduct.segreDehom_substLeft`: Substituting `x_k y_j` for `x_k`
  and then dehomogenising at `(i, j)` is dehomogenising at `i`, followed by the inclusion of the
  variables.
* `DCAG.AlgebraicGeometry.SegreChartProduct.fromAwayS_chartMapLeft`: Under the isomorphisms of the
  chart rings with polynomial rings, `chartMapLeft` is the inclusion of the variables.

## References

* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
-/

@[expose] public noncomputable section

open MvPolynomial TensorProduct
open DCAG.RingTheory.SegreProduct DCAG.RingTheory.SegreProjection
open DCAG.AlgebraicGeometry.SegreCharts DCAG.AlgebraicGeometry.SegreChartRing
open DCAG.AlgebraicGeometry.PolyChart DCAG.AlgebraicGeometry.SegreProjection

namespace DCAG.AlgebraicGeometry.SegreChartProduct

universe w u v

/-! ### Transporting a homogeneous localisation along an equality of elements -/

section AwayCongr

variable {A : Type u} [CommRing A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- For `f = g` in a graded ring, the isomorphism of the degree-zero homogeneous localisations at
`f` and at `g`. -/
def awayCongr {f g : A} (h : f = g) :
    HomogeneousLocalization.Away 𝒜 f ≃+* HomogeneousLocalization.Away 𝒜 g :=
  h ▸ RingEquiv.refl _

/-- `awayCongr` sends the fraction `x / f ^ n` to the fraction `x / g ^ n`. -/
theorem awayCongr_mk {f g : A} (h : f = g) {d : ℕ} (hf : f ∈ 𝒜 d) (n : ℕ) (x : A)
    (hx : x ∈ 𝒜 (n • d)) :
    awayCongr 𝒜 h (HomogeneousLocalization.Away.mk 𝒜 hf n x hx) =
      HomogeneousLocalization.Away.mk 𝒜 (h ▸ hf) n x hx := by
  subst h
  rfl

end AwayCongr

/-! ### Dehomogenisation after substitution -/

section Dehom

variable (R : Type u) [CommRing R] (X Y : Type v) [DecidableEq X] [DecidableEq Y]
  (i : X) (j : Y)

/-- Substituting `x_k y_j` for `x_k` and then dehomogenising at `(i, j)` is dehomogenising at `i`,
followed by the inclusion of the variables. -/
theorem segreDehom_substLeft (p : MvPolynomial X R) :
    segreDehom R X Y i j (substLeft R X Y j p) =
      MvPolynomial.rename Sum.inl (dehom R i p) := by
  have h : (segreDehom R X Y i j).comp (substLeft R X Y j).toRingHom =
      ((MvPolynomial.rename (Sum.inl : {k : X // k ≠ i} → _) :
          MvPolynomial {k : X // k ≠ i} R →ₐ[R]
            MvPolynomial ({k : X // k ≠ i} ⊕ {l : Y // l ≠ j}) R).toRingHom).comp
        (dehom R i) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun k ↦ ?_)
    · simp [segreDehom_apply, dehom_C]
    · by_cases hk : k = i
      · subst hk
        simp [segreDehom_apply, dehom_X_self, substLeft_X, gen_eq]
      · simp [segreDehom_apply, dehom_X_of_ne R i hk, substLeft_X, gen_eq,
          dehomAmbient_X_inl_of_ne R X Y i j hk]
  exact DFunLike.congr_fun h p

/-- The analogue of `DCAG.AlgebraicGeometry.SegreChartProduct.segreDehom_substLeft` for the other
factor. -/
theorem segreDehom_substRight (q : MvPolynomial Y R) :
    segreDehom R X Y i j (substRight R X Y i q) =
      MvPolynomial.rename Sum.inr (dehom R j q) := by
  have h : (segreDehom R X Y i j).comp (substRight R X Y i).toRingHom =
      ((MvPolynomial.rename (Sum.inr : {l : Y // l ≠ j} → _) :
          MvPolynomial {l : Y // l ≠ j} R →ₐ[R]
            MvPolynomial ({k : X // k ≠ i} ⊕ {l : Y // l ≠ j}) R).toRingHom).comp
        (dehom R j) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun l ↦ ?_)
    · simp [segreDehom_apply, dehom_C]
    · by_cases hl : l = j
      · subst hl
        simp [segreDehom_apply, dehom_X_self, substRight_X, gen_eq]
      · simp [segreDehom_apply, dehom_X_of_ne R j hl, substRight_X, gen_eq,
          dehomAmbient_X_inr_of_ne R X Y i j hl]
  exact DFunLike.congr_fun h q

end Dehom

/-! ### The two chart maps -/

section ChartMaps

variable (R : Type u) [CommRing R] (X Y : Type v) (i : X) (j : Y)
  [GradedAlgebra (grading R X Y)]

/-- `fromAway` sends the fraction `p / x_i ^ n` to the dehomogenisation of `p`. -/
private theorem fromAway_mk {ι : Type v} [DecidableEq ι] (i : ι) (n : ℕ) (p : MvPolynomial ι R)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule ι R (n • 1))
    [GradedAlgebra (MvPolynomial.homogeneousSubmodule ι R)] :
    fromAway R i (HomogeneousLocalization.Away.mk _ (X_mem_one R i) n p hp) = dehom R i p := by
  simp only [fromAway, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk]
  exact awayLift_dehom_mk R i p n

/-- `fromAwayS` sends the fraction `a / (x_i y_j) ^ n` to the Segre dehomogenisation of `a`. -/
private theorem fromAwayS_mk [DecidableEq X] [DecidableEq Y] (n : ℕ) (a : segre R X Y)
    (ha : a ∈ grading R X Y (n • 1)) :
    fromAwayS R X Y i j (HomogeneousLocalization.Away.mk (grading R X Y)
      (genSub_mem_grading_one R X Y (i, j)) n a ha) = segreDehom R X Y i j a := by
  simp only [fromAwayS, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  exact awayLift_segreDehom_mk R X Y i j _ n

section Left

variable [GradedAlgebra (MvPolynomial.homogeneousSubmodule X R)]

/-- The map `R[x]_{(x_i)} → S_{(x_i y_j)}` of degree-zero homogeneous localisations given by the
substitution of `x_k y_j` for `x_k`. -/
def chartMapLeft :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule X R) (MvPolynomial.X i) →+*
      HomogeneousLocalization.Away (grading R X Y) (genSub R X Y (i, j)) :=
  (awayCongr (grading R X Y) (substLeftGraded_X R X Y j i)).toRingHom.comp
    (HomogeneousLocalization.Away.map (substLeftGraded R X Y j) (MvPolynomial.X i))

/-- The left chart map sends the fraction `p / x_i ^ n` to the fraction
`substLeft R X Y j p / (x_i y_j) ^ n`. -/
theorem chartMapLeft_mk (n : ℕ) (p : MvPolynomial X R)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule X R (n • 1)) :
    chartMapLeft R X Y i j
        (HomogeneousLocalization.Away.mk _ (X_mem_one R i) n p hp) =
      HomogeneousLocalization.Away.mk (grading R X Y) (genSub_mem_grading_one R X Y (i, j)) n
        (substLeft R X Y j p) ((substLeftGraded R X Y j).map_mem hp) := by
  rw [chartMapLeft, RingHom.comp_apply, HomogeneousLocalization.Away.map_mk,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, awayCongr_mk]
  rfl

section Dehomogenise

variable [DecidableEq X] [DecidableEq Y]

/-- Under the isomorphisms of the chart rings with polynomial rings, `chartMapLeft` is the inclusion
of the variables. -/
theorem fromAwayS_chartMapLeft
    (z : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule X R)
      (MvPolynomial.X i)) :
    fromAwayS R X Y i j (chartMapLeft R X Y i j z) =
      MvPolynomial.rename Sum.inl (fromAway R i z) := by
  obtain ⟨n, p, hp, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective _ (X_mem_one R i) z
  rw [chartMapLeft_mk, fromAway_mk]
  exact (fromAwayS_mk R X Y i j n _ _).trans (segreDehom_substLeft R X Y i j p)

end Dehomogenise

end Left

section Right

variable [GradedAlgebra (MvPolynomial.homogeneousSubmodule Y R)]

/-- The map `R[y]_{(y_j)} → S_{(x_i y_j)}` of degree-zero homogeneous localisations given by the
substitution of `x_i y_l` for `y_l`. -/
def chartMapRight :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule Y R) (MvPolynomial.X j) →+*
      HomogeneousLocalization.Away (grading R X Y) (genSub R X Y (i, j)) :=
  (awayCongr (grading R X Y) (substRightGraded_X R X Y i j)).toRingHom.comp
    (HomogeneousLocalization.Away.map (substRightGraded R X Y i) (MvPolynomial.X j))

/-- The right chart map sends the fraction `q / y_j ^ n` to the fraction
`substRight R X Y i q / (x_i y_j) ^ n`. -/
theorem chartMapRight_mk (n : ℕ) (q : MvPolynomial Y R)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule Y R (n • 1)) :
    chartMapRight R X Y i j
        (HomogeneousLocalization.Away.mk _ (X_mem_one R j) n q hq) =
      HomogeneousLocalization.Away.mk (grading R X Y) (genSub_mem_grading_one R X Y (i, j)) n
        (substRight R X Y i q) ((substRightGraded R X Y i).map_mem hq) := by
  rw [chartMapRight, RingHom.comp_apply, HomogeneousLocalization.Away.map_mk,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, awayCongr_mk]
  rfl

section Dehomogenise

variable [DecidableEq X] [DecidableEq Y]

/-- The analogue of `DCAG.AlgebraicGeometry.SegreChartProduct.fromAwayS_chartMapLeft` for the other
factor. -/
theorem fromAwayS_chartMapRight
    (w : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule Y R)
      (MvPolynomial.X j)) :
    fromAwayS R X Y i j (chartMapRight R X Y i j w) =
      MvPolynomial.rename Sum.inr (fromAway R j w) := by
  obtain ⟨n, q, hq, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective _ (X_mem_one R j) w
  rw [chartMapRight_mk, fromAway_mk]
  exact (fromAwayS_mk R X Y i j n _ _).trans (segreDehom_substRight R X Y i j q)

end Dehomogenise

end Right

end ChartMaps

/-! ### The renaming maps, read through `MvPolynomial.tensorEquivSum` -/

section TensorEquivSum

variable (R : Type u) [CommRing R] (X Y : Type v) (i : X) (j : Y)

/-- `MvPolynomial.tensorEquivSum` sends `a ⊗ 1` to the renaming of `a` into the left summand. -/
theorem tensorEquivSum_tmul_one (a : MvPolynomial {k : X // k ≠ i} R) :
    MvPolynomial.tensorEquivSum R {k : X // k ≠ i} {l : Y // l ≠ j} R
        (a ⊗ₜ[R] (1 : MvPolynomial {l : Y // l ≠ j} R)) =
      MvPolynomial.rename Sum.inl a := by
  have h : (MvPolynomial.tensorEquivSum R {k : X // k ≠ i} {l : Y // l ≠ j} R).toAlgHom.comp
        (Algebra.TensorProduct.includeLeft (R := R) (S := R)
          (B := MvPolynomial {l : Y // l ≠ j} R)) =
      (MvPolynomial.rename (Sum.inl : {k : X // k ≠ i} → _) :
        MvPolynomial {k : X // k ≠ i} R →ₐ[R]
          MvPolynomial ({k : X // k ≠ i} ⊕ {l : Y // l ≠ j}) R) := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    simp [MvPolynomial.tensorEquivSum_X_tmul_one]
  exact DFunLike.congr_fun h a

/-- `MvPolynomial.tensorEquivSum` sends `1 ⊗ b` to the renaming of `b` into the right summand. -/
theorem tensorEquivSum_one_tmul (b : MvPolynomial {l : Y // l ≠ j} R) :
    MvPolynomial.tensorEquivSum R {k : X // k ≠ i} {l : Y // l ≠ j} R
        ((1 : MvPolynomial {k : X // k ≠ i} R) ⊗ₜ[R] b) =
      MvPolynomial.rename Sum.inr b := by
  have h : ((MvPolynomial.tensorEquivSum R {k : X // k ≠ i} {l : Y // l ≠ j}
          R).toAlgHom.restrictScalars R).comp
        (Algebra.TensorProduct.includeRight (R := R)
          (A := MvPolynomial {k : X // k ≠ i} R)) =
      (MvPolynomial.rename (Sum.inr : {l : Y // l ≠ j} → _) :
        MvPolynomial {l : Y // l ≠ j} R →ₐ[R]
          MvPolynomial ({k : X // k ≠ i} ⊕ {l : Y // l ≠ j}) R) := by
    refine MvPolynomial.algHom_ext fun l ↦ ?_
    simp [MvPolynomial.tensorEquivSum_one_tmul_X]
  exact DFunLike.congr_fun h b

end TensorEquivSum

/-! ### The Segre chart ring is the tensor product of the two chart rings -/

section Tensor

variable (R : Type u) [CommRing R] (X Y : Type v) [DecidableEq X] [DecidableEq Y]
  (i : X) (j : Y) [GradedAlgebra (grading R X Y)]
  [GradedAlgebra (MvPolynomial.homogeneousSubmodule X R)]
  [GradedAlgebra (MvPolynomial.homogeneousSubmodule Y R)]

omit [GradedAlgebra (MvPolynomial.homogeneousSubmodule Y R)] in
/-- Under `segreChartTensorIso` the left chart map is the inclusion of the left tensor factor. -/
theorem segreChartTensorIso_chartMapLeft
    (z : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule X R)
      (MvPolynomial.X i)) :
    segreChartTensorIso R X Y i j (chartMapLeft R X Y i j z) =
      (fromAway R i z) ⊗ₜ[R] (1 : MvPolynomial {l : Y // l ≠ j} R) := by
  rw [segreChartTensorIso, RingEquiv.trans_apply, segreChartIso_apply,
    fromAwayS_chartMapLeft, ← tensorEquivSum_tmul_one R X Y i j (fromAway R i z)]
  exact (MvPolynomial.tensorEquivSum R {k : X // k ≠ i} {l : Y // l ≠ j} R).symm_apply_apply _

omit [GradedAlgebra (MvPolynomial.homogeneousSubmodule X R)] in
/-- Under `segreChartTensorIso` the right chart map is the inclusion of the right tensor factor. -/
theorem segreChartTensorIso_chartMapRight
    (w : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule Y R)
      (MvPolynomial.X j)) :
    segreChartTensorIso R X Y i j (chartMapRight R X Y i j w) =
      (1 : MvPolynomial {k : X // k ≠ i} R) ⊗ₜ[R] (fromAway R j w) := by
  rw [segreChartTensorIso, RingEquiv.trans_apply, segreChartIso_apply,
    fromAwayS_chartMapRight, ← tensorEquivSum_one_tmul R X Y i j (fromAway R j w)]
  exact (MvPolynomial.tensorEquivSum R {k : X // k ≠ i} {l : Y // l ≠ j} R).symm_apply_apply _

end Tensor

end DCAG.AlgebraicGeometry.SegreChartProduct
