/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Curves.InseparablePlaneCubic.Defs
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeCurveDimension
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeFunctionField
public import StacksFrontier.AlgebraicGeometry.Curves.InseparableGenusChangeProjection
public import StacksFrontier.AlgebraicGeometry.ProjPolynomialSections.GradedIso
public import StacksFrontier.AlgebraicGeometry.RelativeProj.Comparison
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.ImpliedProperties.LocalDomain
public import StacksFrontier.RingTheory.IntegrallyClosed.Stability
public import StacksFrontier.RingTheory.Smooth.RegularRing

/-!
# A regular plane cubic which is not smooth

Let `k` be a field of characteristic `3` and `a ∈ k`.  The plane cubic
`T₁²T₀ - T₂³ + aT₀³ = 0` of [Stacks, Tag 0CD1] is regular if `a` is not a cube (AxiomMath's
`Stacks.Curves.InseparableGenus.isRegular_planeCubicCurve`), and it is never smooth over `k`
([Kol11, Remark 16]).  The same holds for the plane cubic `T₁²T₀ + T₂³ - tT₀³ = 0` with `t = -a`,
which is isomorphic to it by `T₂ ↦ -T₂`.

## Main definitions

* `Stacks.Curves.InseparableGenus.negPlaneCubicCurve` (defined in
  `FourierMukai/ForStacks/AlgebraicGeometry/Curves/InseparablePlaneCubic/Defs.lean`):
  the plane cubic `T₁²T₀ + T₂³ - tT₀³ = 0`.
* `Stacks.Curves.InseparableGenus.negPlaneCubicCurveIso`: its isomorphism with AxiomMath's.

## Main results

* `Stacks.Curves.InseparableGenus.not_isRegularLocalRing_planeCubicSingularPoint`: over an
  extension of `k` in which `a = b³`, the affine curve `x² = y³ - a` is singular at `x = 0`,
  `y = b`.
* `Stacks.Curves.InseparableGenus.not_smooth_planeCubicChart`: the affine curve `x² = y³ - a` is not
  smooth over `k`.
* `Stacks.Curves.InseparableGenus.not_smooth_planeCubicCurve`,
  `Stacks.Curves.InseparableGenus.not_smooth_negPlaneCubicCurve`: the plane cubics are not smooth
  over `k`.
* `Stacks.Curves.InseparableGenus.isRegular_negPlaneCubicCurve`: the second one is regular if `t` is
  not a cube.

## References

* [Kol11] J. Kollár, *Simultaneous normalization and algebra husks*, Asian J. Math. 15 (2011),
  no. 3, 437–450, Remark 16.
* [Stacks Project, Tag 0CD1](https://stacks.math.columbia.edu/tag/0CD1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.ProjectiveChart Stacks.AlgebraicGeometry.ProjPolyChart Stacks.ProjQuotientChartIdeal
open Stacks.RingTheory.HomogeneousQuotient (quotientGrading quotientMk quotientGrading_mk_mem
  mem_quotientGrading_iff)

universe u

namespace Stacks.Curves.InseparableGenus

attribute [local instance] MvPolynomial.gradedAlgebra

section CubeRoot

open TensorProduct

variable (k : Type u) [Field k] [CharP k 3] (a : k) {L : Type u} [Field L] [Algebra k L] {b : L}

/-- If `a = b³` in an extension `L` of `k`, the affine curve `x² = y³ - a` has over `L` the
parametrization `x = s³`, `y = s² + b`. -/
def planeCubicChartParam (hb : b ^ 3 = algebraMap k L a) :
    L ⊗[k] planeCubicChart k a →ₐ[L] Polynomial L :=
  Algebra.TensorProduct.lift (Algebra.ofId L (Polynomial L))
    (Ideal.Quotient.liftₐ _
      (MvPolynomial.aeval ![Polynomial.X ^ 3, Polynomial.X ^ 2 + Polynomial.C b]) (by
      intro f hf
      obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton.1 hf
      have : CharP L 3 := charP_of_injective_algebraMap (algebraMap k L).injective 3
      have h : (Polynomial.X ^ 2 + Polynomial.C b : Polynomial L) ^ 3 =
          Polynomial.X ^ 6 + Polynomial.C (algebraMap k L a) := by
        rw [add_pow_char, ← Polynomial.C_pow, hb]
        ring
      rw [map_mul]
      refine mul_eq_zero_of_left ?_ _
      simp only [map_add, map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Matrix.cons_val_zero, Matrix.cons_val_one, h]
      rw [IsScalarTower.algebraMap_apply k L (Polynomial L), Polynomial.algebraMap_eq]
      ring))
    fun _ _ ↦ Commute.all _ _

/-- The coordinate `x` of the curve over `L`. -/
def planeCubicX : L ⊗[k] planeCubicChart k a := 1 ⊗ₜ Ideal.Quotient.mk _ (MvPolynomial.X 0)

/-- The coordinate `y` of the curve over `L`. -/
def planeCubicY : L ⊗[k] planeCubicChart k a := 1 ⊗ₜ Ideal.Quotient.mk _ (MvPolynomial.X 1)

variable (hb : b ^ 3 = algebraMap k L a)

/-- Let `k` have characteristic 3 and let `b³ = a` in the extension `L` of `k`. The parametrization
sends `l ⊗ p`, for `l ∈ L` and the class of a polynomial `p(x, y)` over `k`, to
`l · p(s³, s² + b)`. -/
theorem planeCubicChartParam_tmul_mk (l : L) (p : MvPolynomial (Fin 2) k) :
    planeCubicChartParam k a hb (l ⊗ₜ Ideal.Quotient.mk _ p) =
      Polynomial.C l *
        MvPolynomial.aeval ![Polynomial.X ^ 3, Polynomial.X ^ 2 + Polynomial.C b] p :=
  rfl

/-- Let `k` have characteristic 3 and let `b³ = a` in the extension `L` of `k`. The parametrization
of the affine curve `x² = y³ - a` over `L` sends the coordinate `x` to `s³`. -/
theorem planeCubicChartParam_X :
    planeCubicChartParam k a hb (planeCubicX k a) = Polynomial.X ^ 3 := by
  rw [planeCubicX, planeCubicChartParam_tmul_mk, map_one, one_mul, MvPolynomial.aeval_X]
  rfl

/-- Let `k` have characteristic 3 and let `b³ = a` in the extension `L` of `k`. The parametrization
of the affine curve `x² = y³ - a` over `L` sends the coordinate `y` to `s² + b`. -/
theorem planeCubicChartParam_Y :
    planeCubicChartParam k a hb (planeCubicY k a) = Polynomial.X ^ 2 + Polynomial.C b := by
  rw [planeCubicY, planeCubicChartParam_tmul_mk, map_one, one_mul, MvPolynomial.aeval_X]
  rfl

include hb in
/-- Over `L` the equation of the curve is `x² = (y - b)³`. -/
theorem planeCubicX_sq : (planeCubicX k a : L ⊗[k] planeCubicChart k a) ^ 2 =
    (planeCubicY k a - algebraMap L _ b) ^ 3 := by
  have : CharP L 3 := charP_of_injective_algebraMap (algebraMap k L).injective 3
  have : CharP (L ⊗[k] planeCubicChart k a) 3 :=
    charP_of_injective_algebraMap (algebraMap L _).injective 3
  have h : (Ideal.Quotient.mk _ (MvPolynomial.X 0) : planeCubicChart k a) ^ 2 =
      Ideal.Quotient.mk _ (MvPolynomial.X 1) ^ 3 - algebraMap k _ a := by
    rw [← sub_eq_zero, sub_sub_eq_add_sub, add_sub_right_comm]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [planeCubicX, planeCubicY, sub_pow_char, ← map_pow, hb, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, one_pow, one_pow, h, tmul_sub, ← IsScalarTower.algebraMap_apply,
    Algebra.TensorProduct.algebraMap_apply']

/-- The functions on the curve have no linear term in the parameter `s`. -/
theorem coeff_one_planeCubicChartParam (w : L ⊗[k] planeCubicChart k a) :
    (planeCubicChartParam k a hb w).coeff 1 = 0 := by
  induction w with
  | add w w' h h' => rw [map_add, Polynomial.coeff_add, h, h', add_zero]
  | tmul l z =>
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [planeCubicChartParam_tmul_mk, Polynomial.coeff_C_mul]
    refine mul_eq_zero_of_right _ ?_
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply k L (Polynomial L),
        Polynomial.algebraMap_eq, Polynomial.coeff_C_succ]
    | add p p' h h' => rw [map_add, Polynomial.coeff_add, h, h', add_zero]
    | mul_X p i h =>
      rw [map_mul, MvPolynomial.aeval_X]
      fin_cases i
      · simp [Polynomial.coeff_mul_X_pow']
      · simp [mul_add, Polynomial.coeff_mul_X_pow', h]

/-- The point `x = 0`, `y = b` of the curve over `L`, that is, `s = 0`. -/
def planeCubicSingularPoint : Ideal (L ⊗[k] planeCubicChart k a) :=
  RingHom.ker ((Polynomial.constantCoeff (R := L)).comp (planeCubicChartParam k a hb).toRingHom)

/-- Let `k` have characteristic 3 and let `b³ = a` in the extension `L` of `k`. A function on the
affine curve over `L` vanishes at the point `x = 0`, `y = b` if and only if its image in `L[s]`
under the parametrization has constant term zero. -/
theorem mem_planeCubicSingularPoint_iff (w : L ⊗[k] planeCubicChart k a) :
    w ∈ planeCubicSingularPoint k a hb ↔ (planeCubicChartParam k a hb w).coeff 0 = 0 :=
  Iff.rfl

instance : (planeCubicSingularPoint k a hb).IsPrime := RingHom.ker_isPrime _

/-- **Over an extension `L` of `k` in which `a = b³`, the affine curve `x² = y³ - a` is singular at
the point `x = 0`, `y = b`**: its local ring there is not regular.  The equation is `x² = (y - b)³`,
so in a regular, hence integrally closed, local ring `y - b` would divide `x`; in the
parametrization `x = s³`, `y - b = s²` it does not. -/
theorem not_isRegularLocalRing_planeCubicSingularPoint :
    ¬ IsRegularLocalRing (Localization.AtPrime (planeCubicSingularPoint k a hb)) := by
  intro _
  let m := planeCubicSingularPoint k a hb
  let u : L ⊗[k] planeCubicChart k a := planeCubicY k a - algebraMap L _ b
  let j := algebraMap (L ⊗[k] planeCubicChart k a) (Localization.AtPrime m)
  have := IsRegularLocalRing.isDomain (Localization.AtPrime m)
  have := isIntegrallyClosed_of_isRegularLocalRing (Localization.AtPrime m)
  let x : L ⊗[k] planeCubicChart k a := planeCubicX k a
  obtain ⟨c, hc⟩ : j u ∣ j x := by
    rw [← IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero, ← map_pow, ← map_pow,
      planeCubicX_sq k a hb]
    exact map_dvd j (pow_dvd_pow u (by norm_num))
  obtain ⟨⟨w, s⟩, hw⟩ := IsLocalization.surj m.primeCompl c
  obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists m.primeCompl (Localization.AtPrime m)
    (x := x * s) (y := u * w)).1 (by
      rw [map_mul, map_mul, ← hw, ← mul_assoc]
      exact congrArg (· * _) hc)
  have h := congrArg (planeCubicChartParam k a hb) ht
  have ht₀ : planeCubicChartParam k a hb t ≠ 0 := fun h₀ ↦
    t.2 ((mem_planeCubicSingularPoint_iff k a hb _).2 (by rw [h₀, Polynomial.coeff_zero]))
  have hu : planeCubicChartParam k a hb u = Polynomial.X ^ 2 := by
    rw [map_sub, planeCubicChartParam_Y, AlgHom.commutes, Polynomial.algebraMap_eq,
      add_sub_cancel_right]
  simp only [x, map_mul, hu, planeCubicChartParam_X] at h
  have h' : Polynomial.X * planeCubicChartParam k a hb s = planeCubicChartParam k a hb w :=
    mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) (by
      rw [← mul_left_cancel₀ ht₀ h]; ring)
  refine s.2 ((mem_planeCubicSingularPoint_iff k a hb _).2 ?_)
  rw [← Polynomial.coeff_X_mul, h', coeff_one_planeCubicChartParam]

end CubeRoot

/-- In characteristic `3` the affine curve `x² = y³ - a` is not smooth over `k`
([Kol11, Remark 16]): over `k(b)`, where `b³ = a`, it is singular at `x = 0`, `y = b`, and a smooth
curve is regular over every extension of `k`. -/
theorem not_smooth_planeCubicChart (k : Type u) [Field k] [CharP k 3] (a : k) :
    ¬ Algebra.Smooth k (planeCubicChart k a) := by
  intro _
  obtain ⟨b, hb⟩ : ∃ b : AlgebraicClosure k, b ^ 3 = algebraMap k _ a :=
    IsAlgClosed.exists_pow_nat_eq _ three_pos
  let L := IntermediateField.adjoin k {b}
  let b' : L := ⟨b, IntermediateField.mem_adjoin_simple_self k b⟩
  have hb' : b' ^ 3 = algebraMap k L a := Subtype.ext hb
  have := Algebra.isRegularRing_of_smooth L (TensorProduct k L (planeCubicChart k a))
  exact not_isRegularLocalRing_planeCubicSingularPoint k a hb' inferInstance

/-- The plane cubic `T₁²T₀ - T₂³ + aT₀³ = 0` over a field of characteristic `3` is not smooth
([Kol11, Remark 16]). -/
theorem not_smooth_planeCubicCurve (k : Type u) [Field k] [CharP k 3] (a : k) :
    ¬ Smooth (planeCubicEmbedding k a ≫ projToSpecCoeff k 2) := by
  intro h
  let i := planeCubicEmbedding k a
  let U : (planeCubicCurve k a).affineOpens := ⟨subschemeChart i 0, isAffineOpen_subschemeChart i 0⟩
  have hU : RingHom.Smooth ((i ≫ projToSpecCoeff k 2).appLE ⊤ U.1 le_top).hom :=
    HasRingHomProperty.appLE @Smooth _ h ⟨⊤, isAffineOpen_top _⟩ U le_top
  let e : k ≃+* Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have hc : ((planeCubicChartEquiv k a).symm.toRingHom.comp
      ((i ≫ projToSpecCoeff k 2).appLE ⊤ U.1 le_top).hom).comp e.toRingHom =
        algebraMap k (planeCubicChart k a) := by
    ext r
    refine (planeCubicChartEquiv k a).symm_apply_eq.2 ?_
    exact (chartPresentation_C i 0 r).symm
  have hs : (algebraMap k (planeCubicChart k a)).Smooth := by
    rw [← hc]
    exact RingHom.Smooth.respectsIso.2 _ e
      (RingHom.Smooth.respectsIso.1 _ (planeCubicChartEquiv k a).symm hU)
  rw [RingHom.smooth_algebraMap] at hs
  exact not_smooth_planeCubicChart k a hs

/-! ### The plane cubic `T₁²T₀ + T₂³ - tT₀³ = 0` -/

/-- The polynomial `T₁²T₀ + T₂³ - tT₀³` is homogeneous of degree three. -/
theorem negPlaneCubic_isHomogeneous (k : Type u) [CommRing k] (t : k) :
    (negPlaneCubic k t).IsHomogeneous 3 :=
  (((MvPolynomial.isHomogeneous_X_pow (R := k) 1 2).mul
      (MvPolynomial.isHomogeneous_X (R := k) 0)).add
    (MvPolynomial.isHomogeneous_X_pow (R := k) 2 3)).sub
      ((MvPolynomial.isHomogeneous_X_pow (R := k) 0 3).C_mul t)

variable (k : Type u) [Field k] (t : k)

/-- The change of coordinates `T₂ ↦ -T₂` of `k[T₀, T₁, T₂]`, as a homomorphism of graded rings. -/
def negCoordHom : MvPolynomial.homogeneousSubmodule (Fin 3) k →+*ᵍ
    MvPolynomial.homogeneousSubmodule (Fin 3) k where
  __ := (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, -MvPolynomial.X 2] :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 3) k).toRingHom
  map_mem {i p} hp := by
    have h : (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, -MvPolynomial.X 2] p :
        MvPolynomial (Fin 3) k).IsHomogeneous (1 * i) :=
      ((MvPolynomial.mem_homogeneousSubmodule i p).1 hp).aeval _ fun j ↦ by
        fin_cases j
        · exact MvPolynomial.isHomogeneous_X k 0
        · exact MvPolynomial.isHomogeneous_X k 1
        · exact (MvPolynomial.isHomogeneous_X k 2).neg
    exact (MvPolynomial.mem_homogeneousSubmodule i _).2 (one_mul i ▸ h)

/-- The change of coordinates sends a polynomial `p(T₀, T₁, T₂)` to `p(T₀, T₁, -T₂)`. -/
theorem negCoordHom_apply (p : MvPolynomial (Fin 3) k) : negCoordHom k p =
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, -MvPolynomial.X 2] p := rfl

/-- The change of coordinates `T₂ ↦ -T₂` is an involution. -/
theorem negCoordHom_negCoordHom (p : MvPolynomial (Fin 3) k) :
    negCoordHom k (negCoordHom k p) = p := by
  rw [negCoordHom_apply, negCoordHom_apply, ← AlgHom.comp_apply]
  conv_rhs => rw [← AlgHom.id_apply (R := k) p]
  congr 1
  refine MvPolynomial.algHom_ext fun j ↦ ?_
  fin_cases j <;> simp

/-- The change of coordinates exchanges the two cubics. -/
theorem negCoordHom_planeCubic : negCoordHom k (planeCubic k (-t)) = negPlaneCubic k t := by
  simp only [negCoordHom_apply, planeCubic, negPlaneCubic, map_add, map_sub, map_mul, map_pow,
    MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_neg]
  simp
  ring

/-- The homomorphism of graded rings `k[T]/I ⟶ k[T]/J` induced by `T₂ ↦ -T₂`, for homogeneous ideals
`I` and `J` such that it maps `I` into `J`. -/
def negCoordQuotientHom {I J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 3) k)}
    (h : I.toIdeal ≤ J.toIdeal.comap (negCoordHom k).toRingHom) :
    quotientGrading (MvPolynomial.homogeneousSubmodule (Fin 3) k) I →+*ᵍ
      quotientGrading (MvPolynomial.homogeneousSubmodule (Fin 3) k) J where
  __ := Ideal.quotientMap J.toIdeal (negCoordHom k).toRingHom h
  map_mem {_ x} hx := by
    obtain ⟨a, ha, rfl⟩ := (mem_quotientGrading_iff _ _).1 hx
    exact quotientGrading_mk_mem _ _ ((negCoordHom k).map_mem ha)

/-- The homomorphisms induced by `T₂ ↦ -T₂` between `k[T]/I` and `k[T]/J` are inverse to each
other. -/
theorem negCoordQuotientHom_negCoordQuotientHom
    {I J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 3) k)}
    (h : I.toIdeal ≤ J.toIdeal.comap (negCoordHom k).toRingHom)
    (h' : J.toIdeal ≤ I.toIdeal.comap (negCoordHom k).toRingHom)
    (b : MvPolynomial (Fin 3) k ⧸ J.toIdeal) :
    negCoordQuotientHom k h (negCoordQuotientHom k h' b) = b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact congrArg (Ideal.Quotient.mk _) (negCoordHom_negCoordHom k p)

/-- The change of coordinates `T₂ ↦ -T₂` maps the ideal of the plane cubic `T₁²T₀ - T₂³ - tT₀³ = 0`
into the ideal of the plane cubic `T₁²T₀ + T₂³ - tT₀³ = 0`. -/
theorem planeCubicIdeal_le_comap : (planeCubicIdeal k (-t)).toIdeal ≤
    (negPlaneCubicIdeal k t).toIdeal.comap (negCoordHom k).toRingHom :=
  Ideal.span_le.2 (Set.singleton_subset_iff.2 (by
    change negCoordHom k (planeCubic k (-t)) ∈ Ideal.span {negPlaneCubic k t}
    rw [negCoordHom_planeCubic]
    exact Ideal.mem_span_singleton_self _))

/-- The change of coordinates `T₂ ↦ -T₂` maps the ideal of the plane cubic `T₁²T₀ + T₂³ - tT₀³ = 0`
into the ideal of the plane cubic `T₁²T₀ - T₂³ - tT₀³ = 0`. -/
theorem negPlaneCubicIdeal_le_comap : (negPlaneCubicIdeal k t).toIdeal ≤
    (planeCubicIdeal k (-t)).toIdeal.comap (negCoordHom k).toRingHom :=
  Ideal.span_le.2 (Set.singleton_subset_iff.2 (by
    change negCoordHom k (negPlaneCubic k t) ∈ Ideal.span {planeCubic k (-t)}
    rw [← negCoordHom_planeCubic, negCoordHom_negCoordHom]
    exact Ideal.mem_span_singleton_self _))

/-- The change of coordinates `T₂ ↦ -T₂` is an isomorphism from the plane cubic
`T₁²T₀ + T₂³ - tT₀³ = 0` to the plane cubic `T₁²T₀ - T₂³ - tT₀³ = 0`. -/
def negPlaneCubicCurveIso : negPlaneCubicCurve k t ≅ planeCubicCurve k (-t) :=
  Stacks.AlgebraicGeometry.ProjPolynomialSections.projIsoOfGradedSections _ _
    (negCoordQuotientHom k (planeCubicIdeal_le_comap k t))
    (negCoordQuotientHom k (negPlaneCubicIdeal_le_comap k t))
    (negCoordQuotientHom_negCoordQuotientHom k _ _)
    (negCoordQuotientHom_negCoordQuotientHom k _ _)

/-- The irrelevant ideal is generated by its image under `T₂ ↦ -T₂`. -/
theorem irrelevant_le_map_negCoordHom :
    HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 3) k) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 3) k)).map
        (negCoordHom k) :=
  Stacks.AlgebraicGeometry.ProjPolynomialSections.irrelevant_le_map_of_graded_section _ _ _
    (negCoordHom k) (negCoordHom_negCoordHom k)

/-- The automorphism of `ℙ²_k` given by `T₂ ↦ -T₂` is an automorphism over `k`. -/
theorem map_negCoordHom_comp_projToSpecCoeff :
    Proj.map (negCoordHom k) (irrelevant_le_map_negCoordHom k) ≫ projToSpecCoeff k 2 =
      projToSpecCoeff k 2 := by
  have hdom := Stacks.AlgebraicGeometry.ProjShared.mapDomain_eq_top_of_irrelevant_le_map _ _ _
    (irrelevant_le_map_negCoordHom k)
  rw [← Stacks.AlgebraicGeometry.RelativeProj.mapHomOfTop_eq_map _ _ _ _ hdom,
    Stacks.AlgebraicGeometry.RelativeProj.mapHomOfTop, Category.assoc, Category.assoc]
  have h := mapHom_comp_projToSpecCoeff (R := k) (m := 2) (n := 2) (negCoordHom k)
    fun r ↦ MvPolynomial.aeval_C _ r
  refine (congrArg (fun φ ↦ _ ≫ _ ≫ φ) h).trans ?_
  rw [← Category.assoc _ _ (projToSpecCoeff k 2), ← Category.assoc,
    Stacks.AlgebraicGeometry.RelativeProj.topIso_inv_isoOfEq_hom_ι _ _ _ hdom, Category.id_comp]

/-- The closed immersion `Proj (k[T]/I) ⟶ ℙ²_k` is induced by the quotient homomorphism. -/
theorem projQuotientHom_eq_map
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 3) k)) :
    projQuotientHom _ I = Proj.map (quotientMk _ I) (irrelevant_le_map_quotientMk _ I) := rfl

/-- The morphism `Proj (k[T]/J) ⟶ Proj (k[T]/I)` induced by `T₂ ↦ -T₂` is the restriction of the
automorphism `T₂ ↦ -T₂` of `ℙ²_k`. -/
theorem map_negCoordQuotientHom_comp
    {I J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 3) k)}
    (h : I.toIdeal ≤ J.toIdeal.comap (negCoordHom k).toRingHom)
    (hirr : HomogeneousIdeal.irrelevant (quotientGrading _ J) ≤
      (HomogeneousIdeal.irrelevant (quotientGrading _ I)).map (negCoordQuotientHom k h)) :
    Proj.map (negCoordQuotientHom k h) hirr ≫ projQuotientHom _ I =
      projQuotientHom _ J ≫ Proj.map (negCoordHom k) (irrelevant_le_map_negCoordHom k) := by
  have hq : (negCoordQuotientHom k h).comp (quotientMk _ I) =
      (quotientMk _ J).comp (negCoordHom k) := GradedRingHom.ext fun _ ↦ rfl
  rw [projQuotientHom_eq_map, projQuotientHom_eq_map, ← Proj.map_comp, ← Proj.map_comp]
  simp only [hq]

/-- The isomorphism of the two plane cubics is an isomorphism over `k`. -/
theorem negPlaneCubicCurveIso_hom_comp :
    (negPlaneCubicCurveIso k t).hom ≫ planeCubicEmbedding k (-t) ≫ projToSpecCoeff k 2 =
      negPlaneCubicEmbedding k t ≫ projToSpecCoeff k 2 := by
  have h : (negPlaneCubicCurveIso k t).hom ≫ planeCubicEmbedding k (-t) =
      negPlaneCubicEmbedding k t ≫
        Proj.map (negCoordHom k) (irrelevant_le_map_negCoordHom k) := by
    have hirr := Stacks.AlgebraicGeometry.ProjPolynomialSections.irrelevant_le_map_of_graded_section
      _ _ (negCoordQuotientHom k (planeCubicIdeal_le_comap k t))
      (negCoordQuotientHom k (negPlaneCubicIdeal_le_comap k t))
      (negCoordQuotientHom_negCoordQuotientHom k _ _)
    have he : (negPlaneCubicCurveIso k t).hom = Proj.map _ hirr :=
      Stacks.AlgebraicGeometry.RelativeProj.mapHomOfTop_eq_map _ _ _ hirr
        (Stacks.AlgebraicGeometry.ProjShared.mapDomain_eq_top_of_irrelevant_le_map _ _ _ hirr)
    rw [he]
    exact map_negCoordQuotientHom_comp k _ hirr
  rw [reassoc_of% h, map_negCoordHom_comp_projToSpecCoeff]

/-- The plane cubic `T₁²T₀ + T₂³ - tT₀³ = 0` over a field of characteristic `3` is regular if `t` is
not a cube. -/
theorem isRegular_negPlaneCubicCurve [ExpChar k 3] (ht : ∀ b : k, b ^ 3 ≠ t) :
    IsRegular (negPlaneCubicCurve k t) :=
  IsRegular.of_iso (negPlaneCubicCurveIso k t) (isRegular_planeCubicCurve k (-t) fun b hb ↦
    ht (-b) (by rw [Odd.neg_pow (by decide), hb, neg_neg]))

/-- The plane cubic `T₁²T₀ + T₂³ - tT₀³ = 0` over a field of characteristic `3` is not smooth
([Kol11, Remark 16]). -/
theorem not_smooth_negPlaneCubicCurve [CharP k 3] :
    ¬ Smooth (negPlaneCubicEmbedding k t ≫ projToSpecCoeff k 2) := by
  intro h
  refine not_smooth_planeCubicCurve k (-t) ?_
  rw [← (Iso.inv_comp_eq _).2 (negPlaneCubicCurveIso_hom_comp k t).symm]
  infer_instance

end Stacks.Curves.InseparableGenus
