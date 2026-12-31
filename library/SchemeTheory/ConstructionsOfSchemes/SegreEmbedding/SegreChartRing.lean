/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreEmbedding/SegreChartRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.PolyChart
public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.SegreCharts

/-!
# The standard chart ring of the Segre product

The homogeneous localisation of the Segre product at `x_i y_j`, in degree zero, is the tensor
product of two polynomial rings.
-/

@[expose] public section

open MvPolynomial DCAG.RingTheory.SegreProduct DCAG.AlgebraicGeometry.SegreCharts
open DCAG.AlgebraicGeometry.PolyChart

namespace DCAG.AlgebraicGeometry.SegreChartRing

universe v u

variable (R : Type u) [CommRing R] (X Y : Type v) [DecidableEq X] [DecidableEq Y]
  (i : X) (j : Y)

/-! ### Bidegree and total degree -/

omit [DecidableEq X] [DecidableEq Y] in
/-- A polynomial of bidegree `(n, n)` is homogeneous of total degree `n + n`. -/
theorem isHomogeneous_of_mem_gradePiece {n : ℕ} {p : MvPolynomial (X ⊕ Y) R}
    (hp : p ∈ gradePiece R X Y n) : p.IsHomogeneous (n + n) := by
  intro γ hγ
  have hsplit : Finsupp.weight (1 : (X ⊕ Y) → ℕ) γ =
      Finsupp.weight (weightLeft X Y) γ + Finsupp.weight (weightRight X Y) γ := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.weight_apply,
      Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases v <;> simp [weightLeft, weightRight]
  rw [hsplit, hp.1 hγ, hp.2 hγ]

/-! ### Dehomogenisation at a generator -/

/-- Dehomogenisation of the ambient polynomial ring at the pair `(i, j)`: substitute `1` for
`x_i` and for `y_j`, and the corresponding chart variable for every other variable. -/
noncomputable def dehomAmbient :
    MvPolynomial (X ⊕ Y) R →+* MvPolynomial ({k : X // k ≠ i} ⊕ {l : Y // l ≠ j}) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (Sum.elim (fun k ↦ if h : k = i then 1 else MvPolynomial.X (Sum.inl ⟨k, h⟩))
      (fun l ↦ if h : l = j then 1 else MvPolynomial.X (Sum.inr ⟨l, h⟩)))

/-- Dehomogenisation fixes the constants. -/
@[simp] theorem dehomAmbient_C (r : R) :
    dehomAmbient R X Y i j (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [dehomAmbient]

/-- Dehomogenisation at `(i, j)` sends `x_i` to `1`. -/
@[simp] theorem dehomAmbient_X_inl_self :
    dehomAmbient R X Y i j (MvPolynomial.X (Sum.inl i)) = 1 := by
  simp [dehomAmbient]

/-- Dehomogenisation at `(i, j)` sends `y_j` to `1`. -/
@[simp] theorem dehomAmbient_X_inr_self :
    dehomAmbient R X Y i j (MvPolynomial.X (Sum.inr j)) = 1 := by
  simp [dehomAmbient]

/-- Dehomogenisation at `(i, j)` sends `x_k`, for `k ≠ i`, to the chart variable indexed by `k`. -/
theorem dehomAmbient_X_inl_of_ne {k : X} (h : k ≠ i) :
    dehomAmbient R X Y i j (MvPolynomial.X (Sum.inl k)) =
      MvPolynomial.X (Sum.inl ⟨k, h⟩) := by
  simp [dehomAmbient, h]

/-- Dehomogenisation at `(i, j)` sends `y_l`, for `l ≠ j`, to the chart variable indexed by `l`. -/
theorem dehomAmbient_X_inr_of_ne {l : Y} (h : l ≠ j) :
    dehomAmbient R X Y i j (MvPolynomial.X (Sum.inr l)) =
      MvPolynomial.X (Sum.inr ⟨l, h⟩) := by
  simp [dehomAmbient, h]

/-- Dehomogenisation, restricted to the Segre product. -/
noncomputable def segreDehom :
    segre R X Y →+* MvPolynomial ({k : X // k ≠ i} ⊕ {l : Y // l ≠ j}) R :=
  (dehomAmbient R X Y i j).comp (segre R X Y).val.toRingHom

/-- `segreDehom` is `dehomAmbient` applied to the underlying polynomial. -/
theorem segreDehom_apply (a : segre R X Y) :
    segreDehom R X Y i j a = dehomAmbient R X Y i j (a : MvPolynomial (X ⊕ Y) R) := rfl

/-- Dehomogenisation at `(i, j)` sends the generator `x_i y_j` to `1`. -/
@[simp] theorem segreDehom_genSub :
    segreDehom R X Y i j (genSub R X Y (i, j)) = 1 := by
  rw [segreDehom_apply]
  change dehomAmbient R X Y i j (gen R X Y (i, j)) = 1
  rw [gen_eq, map_mul, dehomAmbient_X_inl_self, dehomAmbient_X_inr_self, one_mul]

/-- The dehomogenisation of the generator `x_i y_j` is a unit. -/
theorem isUnit_segreDehom_genSub :
    IsUnit (segreDehom R X Y i j (genSub R X Y (i, j))) := by
  rw [segreDehom_genSub]
  exact isUnit_one

/-! ### The substitutions on the two groups of variables -/

/-- The ring homomorphism `x_k ↦ x_k y_j`, `y_l ↦ x_i y_l` into the Segre product. -/
noncomputable def shiftHom : MvPolynomial (X ⊕ Y) R →+* segre R X Y :=
  MvPolynomial.eval₂Hom (algebraMap R (segre R X Y))
    (Sum.elim (fun k ↦ genSub R X Y (k, j)) (fun l ↦ genSub R X Y (i, l)))

/-- A constant of the Segre product is the constant polynomial in the ambient ring. -/
private theorem coe_algebraMap_segre_aux {S : Type u} [CommRing S] {P Q : Type v} (r : S) :
    ((algebraMap S (segre S P Q) r : segre S P Q) : MvPolynomial (P ⊕ Q) S) =
      MvPolynomial.C r := by
  exact congr($(MvPolynomial.algebraMap_eq S (P ⊕ Q)) r)

omit [DecidableEq X] [DecidableEq Y] in
/-- In the ambient polynomial ring, `shiftHom` is the substitution `x_k ↦ x_k y_j`,
`y_l ↦ x_i y_l`. -/
theorem val_comp_shiftHom :
    (segre R X Y).val.toRingHom.comp (shiftHom R X Y i j) =
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim (fun k ↦ gen R X Y (k, j)) (fun l ↦ gen R X Y (i, l))) := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun v ↦ ?_)
  · simp only [RingHom.comp_apply, shiftHom, MvPolynomial.eval₂Hom_C]
    exact coe_algebraMap_segre_aux r
  · cases v <;> simp [shiftHom, genSub]

omit [DecidableEq X] [DecidableEq Y] in
/-- On the part of degree `n` of the Segre product, multiplying the `x` variables by `y_j` and the
`y` variables by `x_i` is multiplication by `(x_i y_j) ^ n`. -/
theorem shiftHom_of_mem_grading {n : ℕ} (a : segre R X Y) (ha : a ∈ grading R X Y n) :
    shiftHom R X Y i j (a : MvPolynomial (X ⊕ Y) R) = a * genSub R X Y (i, j) ^ n := by
  have hp : (a : MvPolynomial (X ⊕ Y) R) ∈ gradePiece R X Y n := ha
  refine Subtype.ext ?_
  have hval := DFunLike.congr_fun (val_comp_shiftHom R X Y i j) (a : MvPolynomial (X ⊕ Y) R)
  rw [RingHom.comp_apply] at hval
  have hcoe : ((shiftHom R X Y i j (a : MvPolynomial (X ⊕ Y) R) : segre R X Y) :
      MvPolynomial (X ⊕ Y) R) =
      MvPolynomial.eval₂ MvPolynomial.C
        (Sum.elim (fun k ↦ gen R X Y (k, j)) (fun l ↦ gen R X Y (i, l)))
        (a : MvPolynomial (X ⊕ Y) R) := by
    rw [← MvPolynomial.coe_eval₂Hom]
    exact hval
  have hfun : (Sum.elim (fun k ↦ gen R X Y (k, j)) (fun l ↦ gen R X Y (i, l)) :
      X ⊕ Y → MvPolynomial (X ⊕ Y) R) =
      fun v ↦ MvPolynomial.X (Sum.inr j) ^ weightLeft X Y v *
        (MvPolynomial.X (Sum.inl i) ^ weightRight X Y v * MvPolynomial.X v) := by
    funext v
    cases v with
    | inl k => simp [gen_eq, weightLeft, weightRight, mul_comm]
    | inr l => simp [gen_eq, weightLeft, weightRight]
  rw [hcoe, hfun,
    eval₂_mul_pow_weight_of_isWeightedHomogeneous _ _ _ (weightLeft X Y) hp.1,
    eval₂_mul_pow_weight_of_isWeightedHomogeneous _ _ _ (weightRight X Y) hp.2,
    MvPolynomial.eval₂_eta]
  change _ = (a : MvPolynomial (X ⊕ Y) R) * (gen R X Y (i, j)) ^ n
  rw [gen_eq, mul_pow]
  ring

/-! ### The chart ring of the Segre product -/

section Away

variable [GradedAlgebra (DCAG.RingTheory.SegreProduct.grading R X Y)]

omit [DecidableEq X] [DecidableEq Y]
  [GradedAlgebra (DCAG.RingTheory.SegreProduct.grading R X Y)] in
/-- The constants lie in the degree-zero part of the Segre product. -/
theorem algebraMap_mem_grading_zero (r : R) :
    algebraMap R (segre R X Y) r ∈ grading R X Y 0 := by
  rw [mem_grading, coe_algebraMap_segre_aux]
  exact ⟨MvPolynomial.isWeightedHomogeneous_C _ _, MvPolynomial.isWeightedHomogeneous_C _ _⟩

/-- The constants, as a ring homomorphism into the degree-zero part of the Segre product. -/
noncomputable def constHomSegre :
    R →+* (DCAG.RingTheory.SegreProduct.grading R X Y 0) where
  toFun r := ⟨algebraMap R (segre R X Y) r, algebraMap_mem_grading_zero R X Y r⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

/-- The fraction `(x_k y_l) / (x_i y_j)` in the chart ring. -/
noncomputable def genSubQuot (p : X × Y) :
    HomogeneousLocalization.Away
      (DCAG.RingTheory.SegreProduct.grading R X Y) (genSub R X Y (i, j)) :=
  HomogeneousLocalization.Away.mk _ (genSub_mem_grading_one R X Y (i, j)) 1 (genSub R X Y p)
    (by simpa using genSub_mem_grading_one R X Y p)

/-- The comparison homomorphism from the polynomial ring on the chart variables to the chart
ring of the Segre product. -/
noncomputable def toAwayS :
    MvPolynomial ({k : X // k ≠ i} ⊕ {l : Y // l ≠ j}) R →+*
      HomogeneousLocalization.Away
        (DCAG.RingTheory.SegreProduct.grading R X Y) (genSub R X Y (i, j)) :=
  MvPolynomial.eval₂Hom
    ((HomogeneousLocalization.fromZeroRingHom _ _).comp (constHomSegre R X Y))
    (Sum.elim (fun k ↦ genSubQuot R X Y i j (k.1, j))
      (fun l ↦ genSubQuot R X Y i j (i, l.1)))

/-- The comparison homomorphism back, through the localization of the Segre product. -/
noncomputable def fromAwayS :
    HomogeneousLocalization.Away
        (DCAG.RingTheory.SegreProduct.grading R X Y) (genSub R X Y (i, j)) →+*
      MvPolynomial ({k : X // k ≠ i} ⊕ {l : Y // l ≠ j}) R :=
  (Localization.awayLift (segreDehom R X Y i j) (genSub R X Y (i, j))
      (isUnit_segreDehom_genSub R X Y i j)).comp
    (algebraMap (HomogeneousLocalization.Away
      (DCAG.RingTheory.SegreProduct.grading R X Y) (genSub R X Y (i, j)))
      (Localization.Away (genSub R X Y (i, j))))

end Away

/-! ### The two composites -/

/-- `1 / (x_i y_j)`, in the localization of the Segre product at the generator. -/
noncomputable def invGen :
    Localization.Away (genSub R X Y (i, j)) :=
  IsLocalization.Away.invSelf (genSub R X Y (i, j))

omit [DecidableEq X] [DecidableEq Y] in
/-- `invGen` is the fraction `1 / (x_i y_j)`. -/
theorem invGen_eq_mk' :
    invGen R X Y i j = IsLocalization.mk' _ 1
      (⟨genSub R X Y (i, j), Submonoid.mem_powers _⟩ :
        Submonoid.powers (genSub R X Y (i, j))) := rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- The generator `x_i y_j` times `invGen` is `1` in the localization. -/
theorem algebraMap_genSub_mul_invGen :
    algebraMap (segre R X Y) (Localization.Away (genSub R X Y (i, j))) (genSub R X Y (i, j)) *
      invGen R X Y i j = 1 :=
  IsLocalization.Away.mul_invSelf _

section Away2

variable [GradedAlgebra (DCAG.RingTheory.SegreProduct.grading R X Y)]

omit [DecidableEq X] [DecidableEq Y] in
/-- In the localization, `genSubQuot p` is `invGen` times the image of the generator at `p`. -/
theorem val_genSubQuot (p : X × Y) :
    (genSubQuot R X Y i j p).val = invGen R X Y i j *
      algebraMap (segre R X Y) (Localization.Away (genSub R X Y (i, j))) (genSub R X Y p) := by
  rw [genSubQuot, HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk'_apply,
    invGen_eq_mk', mul_comm, ← IsLocalization.mk'_eq_mul_mk'_one]
  congr 1
  exact Subtype.ext (pow_one _)

omit [DecidableEq X] [DecidableEq Y] in
/-- `toAwayS` sends a constant to its image in the localization. -/
theorem val_toAwayS_C (r : R) :
    (toAwayS R X Y i j (MvPolynomial.C r)).val =
      algebraMap (segre R X Y) (Localization.Away (genSub R X Y (i, j)))
        (algebraMap R (segre R X Y) r) := by
  rw [toAwayS, MvPolynomial.eval₂Hom_C]
  exact Localization.mk_one_eq_algebraMap _

/-- The ambient evaluation sending each variable to its ratio with the generator. -/
noncomputable def evalInvGen :
    MvPolynomial (X ⊕ Y) R →+* Localization.Away (genSub R X Y (i, j)) :=
  MvPolynomial.eval₂Hom
    ((algebraMap (segre R X Y) (Localization.Away (genSub R X Y (i, j)))).comp
      (algebraMap R (segre R X Y)))
    (fun v ↦ invGen R X Y i j *
      algebraMap (segre R X Y) (Localization.Away (genSub R X Y (i, j)))
        (Sum.elim (fun k ↦ genSub R X Y (k, j)) (fun l ↦ genSub R X Y (i, l)) v))

/-- Dehomogenising at `(i, j)` and then mapping into the chart ring agrees, in the localization,
with dividing each variable by the generator. -/
theorem comp_toAwayS_dehomAmbient_eq :
    (algebraMap (HomogeneousLocalization.Away
        (DCAG.RingTheory.SegreProduct.grading R X Y) (genSub R X Y (i, j)))
      (Localization.Away (genSub R X Y (i, j)))).comp
        ((toAwayS R X Y i j).comp (dehomAmbient R X Y i j)) = evalInvGen R X Y i j := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun v ↦ ?_)
  · simp only [RingHom.comp_apply, dehomAmbient_C, evalInvGen, MvPolynomial.eval₂Hom_C,
      HomogeneousLocalization.algebraMap_apply]
    exact val_toAwayS_C R X Y i j r
  · simp only [RingHom.comp_apply, evalInvGen, MvPolynomial.eval₂Hom_X',
      HomogeneousLocalization.algebraMap_apply]
    cases v with
    | inl k =>
      by_cases h : k = i
      · subst h
        rw [dehomAmbient_X_inl_self, map_one, HomogeneousLocalization.val_one, Sum.elim_inl,
          mul_comm]
        exact (algebraMap_genSub_mul_invGen R X Y k j).symm
      · rw [dehomAmbient_X_inl_of_ne R X Y i j h, toAwayS, MvPolynomial.eval₂Hom_X',
          Sum.elim_inl, Sum.elim_inl]
        exact val_genSubQuot R X Y i j (k, j)
    | inr l =>
      by_cases h : l = j
      · subst h
        rw [dehomAmbient_X_inr_self, map_one, HomogeneousLocalization.val_one, Sum.elim_inr,
          mul_comm]
        exact (algebraMap_genSub_mul_invGen R X Y i l).symm
      · rw [dehomAmbient_X_inr_of_ne R X Y i j h, toAwayS, MvPolynomial.eval₂Hom_X',
          Sum.elim_inr, Sum.elim_inr]
        exact val_genSubQuot R X Y i j (i, l)

omit [DecidableEq X] [DecidableEq Y]
  [GradedAlgebra (DCAG.RingTheory.SegreProduct.grading R X Y)] in
/-- Sending each variable to the image of its generator in the localization is `shiftHom`
followed by the localization map. -/
theorem evalInvGen_base_eq :
    MvPolynomial.eval₂Hom
      ((algebraMap (segre R X Y) (Localization.Away (genSub R X Y (i, j)))).comp
        (algebraMap R (segre R X Y)))
      (fun v ↦ algebraMap (segre R X Y) (Localization.Away (genSub R X Y (i, j)))
        (Sum.elim (fun k ↦ genSub R X Y (k, j)) (fun l ↦ genSub R X Y (i, l)) v)) =
      (algebraMap (segre R X Y)
        (Localization.Away (genSub R X Y (i, j)))).comp (shiftHom R X Y i j) := by
  refine MvPolynomial.ringHom_ext (fun _ ↦ ?_) (fun _ ↦ ?_) <;> simp [shiftHom]

/-- For `a` of degree `n` in the Segre product, the image of its dehomogenisation is the fraction `a
/ (x_i y_j) ^ n`. -/
theorem val_toAwayS_segreDehom {n : ℕ} (a : segre R X Y) (ha : a ∈ grading R X Y n) :
    (toAwayS R X Y i j (segreDehom R X Y i j a)).val =
      Localization.mk a (⟨genSub R X Y (i, j) ^ n, n, rfl⟩ :
        Submonoid.powers (genSub R X Y (i, j))) := by
  have h := DFunLike.congr_fun (comp_toAwayS_dehomAmbient_eq R X Y i j)
    (a : MvPolynomial (X ⊕ Y) R)
  rw [RingHom.comp_apply, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply] at h
  have hbase := DFunLike.congr_fun (evalInvGen_base_eq R X Y i j) (a : MvPolynomial (X ⊕ Y) R)
  rw [RingHom.comp_apply, shiftHom_of_mem_grading R X Y i j a ha] at hbase
  have hp : (a : MvPolynomial (X ⊕ Y) R) ∈ gradePiece R X Y n := ha
  have hhom : (a : MvPolynomial (X ⊕ Y) R).IsHomogeneous (n + n) :=
    isHomogeneous_of_mem_gradePiece R X Y hp
  rw [segreDehom_apply, h, evalInvGen, MvPolynomial.coe_eval₂Hom,
    eval₂_mul_left_of_isHomogeneous _ _ _ hhom,
    ← MvPolynomial.coe_eval₂Hom, hbase, map_mul, map_pow,
    Localization.mk_eq_mk'_apply, IsLocalization.eq_mk'_iff_mul_eq]
  have hcoe : ((⟨genSub R X Y (i, j) ^ n, n, rfl⟩ :
      Submonoid.powers (genSub R X Y (i, j))) : segre R X Y) =
      genSub R X Y (i, j) ^ n := rfl
  rw [hcoe, map_pow]
  have hunit : invGen R X Y i j ^ (n + n) *
      algebraMap (segre R X Y) (Localization.Away (genSub R X Y (i, j)))
        (genSub R X Y (i, j)) ^ (n + n) = 1 := by
    rw [← mul_pow, mul_comm, algebraMap_genSub_mul_invGen, one_pow]
  linear_combination
    algebraMap (segre R X Y) (Localization.Away (genSub R X Y (i, j))) a * hunit

end Away2

/-! ### The chart ring is a polynomial ring -/

omit [DecidableEq X] [DecidableEq Y] in
/-- A constant of the Segre product is the constant polynomial in the ambient ring. -/
theorem coe_algebraMap_segre (r : R) :
    ((algebraMap R (segre R X Y) r : segre R X Y) : MvPolynomial (X ⊕ Y) R) =
      MvPolynomial.C r :=
  coe_algebraMap_segre_aux r

/-- Dehomogenisation at `(i, j)` sends the generator `x_k y_j` to the chart variable `k`. -/
theorem segreDehom_genSub_inl (k : {k : X // k ≠ i}) :
    segreDehom R X Y i j (genSub R X Y (k.1, j)) = MvPolynomial.X (Sum.inl k) := by
  rw [segreDehom_apply]
  change dehomAmbient R X Y i j (gen R X Y (k.1, j)) = _
  rw [gen_eq, map_mul, dehomAmbient_X_inl_of_ne R X Y i j k.2, dehomAmbient_X_inr_self, mul_one]

/-- Dehomogenisation at `(i, j)` sends the generator `x_i y_l` to the chart variable `l`. -/
theorem segreDehom_genSub_inr (l : {l : Y // l ≠ j}) :
    segreDehom R X Y i j (genSub R X Y (i, l.1)) = MvPolynomial.X (Sum.inr l) := by
  rw [segreDehom_apply]
  change dehomAmbient R X Y i j (gen R X Y (i, l.1)) = _
  rw [gen_eq, map_mul, dehomAmbient_X_inl_self, dehomAmbient_X_inr_of_ne R X Y i j l.2, one_mul]

/-- The lift of `segreDehom` to the localization sends `a / (x_i y_j) ^ n` to the
dehomogenisation of `a`. -/
theorem awayLift_segreDehom_mk (a : segre R X Y) (n : ℕ) :
    Localization.awayLift (segreDehom R X Y i j) (genSub R X Y (i, j))
        (isUnit_segreDehom_genSub R X Y i j)
        (Localization.mk a (⟨genSub R X Y (i, j) ^ n, n, rfl⟩ :
          Submonoid.powers (genSub R X Y (i, j)))) = segreDehom R X Y i j a := by
  rw [Localization.awayLift_mk (segreDehom R X Y i j) (genSub R X Y (i, j)) a 1
    (by rw [segreDehom_genSub, mul_one]) n, one_pow, mul_one]

section Away3

variable [GradedAlgebra (DCAG.RingTheory.SegreProduct.grading R X Y)]

/-- The chart ring maps onto the polynomial ring on the chart variables, with the comparison
homomorphism as a section. -/
theorem fromAwayS_comp_toAwayS :
    (fromAwayS R X Y i j).comp (toAwayS R X Y i j) =
      RingHom.id (MvPolynomial ({k : X // k ≠ i} ⊕ {l : Y // l ≠ j}) R) := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun v ↦ ?_)
  · simp only [RingHom.comp_apply, RingHom.id_apply, fromAwayS,
      HomogeneousLocalization.algebraMap_apply, val_toAwayS_C]
    rw [IsLocalization.Away.lift_eq, segreDehom_apply, coe_algebraMap_segre, dehomAmbient_C]
  · simp only [RingHom.comp_apply, RingHom.id_apply, fromAwayS,
      HomogeneousLocalization.algebraMap_apply, toAwayS, MvPolynomial.eval₂Hom_X']
    cases v with
    | inl k =>
      rw [Sum.elim_inl, genSubQuot, HomogeneousLocalization.Away.val_mk,
        awayLift_segreDehom_mk R X Y i j (genSub R X Y (k.1, j)) 1, segreDehom_genSub_inl]
    | inr l =>
      rw [Sum.elim_inr, genSubQuot, HomogeneousLocalization.Away.val_mk,
        awayLift_segreDehom_mk R X Y i j (genSub R X Y (i, l.1)) 1, segreDehom_genSub_inr]

/-- Every element of the chart ring is the image of its own dehomogenisation. -/
theorem toAwayS_fromAwayS
    (z : HomogeneousLocalization.Away
      (DCAG.RingTheory.SegreProduct.grading R X Y) (genSub R X Y (i, j))) :
    toAwayS R X Y i j (fromAwayS R X Y i j z) = z := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _
    (genSub_mem_grading_one R X Y (i, j)) z
  have ha' : a ∈ DCAG.RingTheory.SegreProduct.grading R X Y n := by simpa using ha
  have hfrom : fromAwayS R X Y i j
      (HomogeneousLocalization.Away.mk _ (genSub_mem_grading_one R X Y (i, j)) n a ha) =
      segreDehom R X Y i j a := by
    simp only [fromAwayS, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
      HomogeneousLocalization.Away.val_mk]
    exact awayLift_segreDehom_mk R X Y i j a n
  rw [hfrom]
  apply HomogeneousLocalization.val_injective
  rw [val_toAwayS_segreDehom R X Y i j a ha', HomogeneousLocalization.Away.val_mk]

/-- The degree-zero homogeneous localisation of the Segre product at `x_i y_j` is the polynomial
ring on the remaining `x` indices and the remaining `y` indices. The variables are the ratios `x_k /
x_i = (x_k y_j) / (x_i y_j)` and `y_l / y_j = (x_i y_l) / (x_i y_j)`. -/
noncomputable def segreChartIso :
    HomogeneousLocalization.Away
        (DCAG.RingTheory.SegreProduct.grading R X Y) (genSub R X Y (i, j)) ≃+*
      MvPolynomial ({k : X // k ≠ i} ⊕ {l : Y // l ≠ j}) R where
  toFun := fromAwayS R X Y i j
  invFun := toAwayS R X Y i j
  left_inv := toAwayS_fromAwayS R X Y i j
  right_inv p := DFunLike.congr_fun (fromAwayS_comp_toAwayS R X Y i j) p
  map_mul' x y := map_mul _ x y
  map_add' x y := map_add _ x y

/-- `segreChartIso` is `fromAwayS`. -/
@[simp] theorem segreChartIso_apply
    (z : HomogeneousLocalization.Away
      (DCAG.RingTheory.SegreProduct.grading R X Y) (genSub R X Y (i, j))) :
    segreChartIso R X Y i j z = fromAwayS R X Y i j z := rfl

/-- The inverse of `segreChartIso` is `toAwayS`. -/
@[simp] theorem segreChartIso_symm_apply
    (p : MvPolynomial ({k : X // k ≠ i} ⊕ {l : Y // l ≠ j}) R) :
    (segreChartIso R X Y i j).symm p = toAwayS R X Y i j p := rfl

/-- The degree-zero homogeneous localisation of the Segre product at `x_i y_j` is the tensor product
over `R` of the polynomial ring on the remaining `x` indices and that on the remaining `y` indices.
-/
noncomputable def segreChartTensorIso :
    HomogeneousLocalization.Away
        (DCAG.RingTheory.SegreProduct.grading R X Y) (genSub R X Y (i, j)) ≃+*
      TensorProduct R (MvPolynomial {k : X // k ≠ i} R) (MvPolynomial {l : Y // l ≠ j} R) :=
  (segreChartIso R X Y i j).trans
    (MvPolynomial.tensorEquivSum R {k : X // k ≠ i} {l : Y // l ≠ j} R).symm.toRingEquiv

end Away3

end DCAG.AlgebraicGeometry.SegreChartRing
