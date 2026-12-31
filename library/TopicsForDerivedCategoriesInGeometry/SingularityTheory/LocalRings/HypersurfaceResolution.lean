/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Preliminaries.Categories.EqToHomAbsorption
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleComposition
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryProducts
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorLeftPropertyP
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.DifferentialGradedAlgebra.HypersurfaceAlgebra
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.ShamashHom
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.ShamashReductionHom

/-!
# The resolution over a hypersurface of a module with a square-zero homotopy

Let `f` be a regular element of a commutative ring `Q`, let $R=Q/(f)$, let `M` be an `R`-module and
$U\to M$ a resolution by free `Q`-modules with a homotopy `σ` such that
$\partial\sigma+\sigma\partial=f$ and $\sigma^2=0$.  Then `U` is a differential graded module over
$A=Q[y\mid\partial(y)=f]$, and the resolution $F(A,U)$ of `M` over `R` of
[Avr98, Theorem 3.1.1] is the complex `G` of `ChainComplex.Shamash`, with the terms
$G_n=\bigoplus_iRx^{(i)}\otimes_QU_{n-2i}$ and the differential
$\partial(x^{(i)}\otimes u)=x^{(i-1)}\otimes\sigma(u)+x^{(i)}\otimes\partial(u)$.  Hence `G` is a
free resolution of `M` over `R`.

## Main definitions

* `DifferentialGraded.LeftModule.stagesEquiv`: the isomorphism
  $U\cong(\Sigma\widetilde A)^{\otimes p}\otimes_QU$.
* `DifferentialGraded.LeftModule.shamashEquiv`: the isomorphism $F_n(A,U)\cong G_n$.

## Main results

* `DifferentialGraded.LeftModule.shamashEquiv_resolutionD`: the isomorphisms commute with the
  differentials.
* `DifferentialGraded.LeftModule.shamash_exact`: `G` is a free resolution of `M` over `R`.

## Implementation notes

The element $x^{(i)}$ is $(-1)^iy\otimes\dots\otimes y$, with `i` factors.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Example 3.1.2.

## Tags

change of rings, hypersurface, free resolution
-/

@[expose] public section

universe u

open DirectSum DifferentialGradedAlgebra DifferentialGradedModule CategoryTheory
open scoped TensorProduct

namespace DifferentialGraded.LeftModule

variable {Q : Type u} [CommRing Q] {f : Q} {U : ℕ → Type u} [∀ j, AddCommGroup (U j)]
  [∀ j, Module Q (U j)]

/-! ### The hypotheses of the theorem -/

private theorem eq_zero_of_d_smul_hypersurfaceVariable (hf : IsSMulRegular Q f) {b : Q}
    (h : (hypersurfaceAlgebra f).d (b • hypersurfaceVariable f) = 0) : b = 0 := by
  rw [map_smul, hypersurfaceAlgebra_d_variable, smul_smul] at h
  have h' : f • b = f • 0 := by
    rw [smul_zero, smul_eq_mul, mul_comm]
    exact (mul_one _).symm.trans (congrArg (TrivSqZeroExt.fst : DualNumber Q → Q) h)
  exact hf h'

/-- The augmentation $Q[y\mid\partial(y)=f]\to Q/(f)$ is a quasi-isomorphism if `f` is regular. -/
theorem isQuasiIsomorphism_hypersurfaceAugmentation (hf : IsSMulRegular Q f) :
    DifferentialGradedModule.IsQuasiIsomorphism
      (augmentationHom (hypersurfaceAugmentation f)) := by
  intro n
  refine ⟨fun r hr _ ↦ ?_, fun x hx hx0 ⟨z, hz, hzx⟩ ↦ ?_⟩
  · by_cases hn : n = 0
    · subst hn
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (show Q ⧸ Ideal.span {f} from r)
      refine ⟨(TrivSqZeroExt.inl q : DualNumber Q), inl_mem_exteriorGrading q, ?_, 0,
        zero_mem _, ?_⟩
      · change (TrivSqZeroExt.inl (f * 0) : DualNumber Q) = 0
        rw [mul_zero, TrivSqZeroExt.inl_zero]
      · exact (map_zero _).trans (sub_self _).symm
    · have h : r = 0 := (Submodule.mem_bot Q).1
        ((degreeZeroGrading_eq_bot Q (Q ⧸ Ideal.span {f}) hn).le hr)
      refine ⟨0, zero_mem _, map_zero _, 0, zero_mem _, ?_⟩
      rw [h, map_zero, map_zero, sub_zero]
  · replace hx : x ∈ (hypersurfaceAlgebra f).grading n := hx
    obtain rfl | ⟨rfl, a, rfl⟩ | ⟨rfl, b, rfl⟩ := hypersurfaceAlgebra_eq_of_mem f hx
    · exact ⟨0, zero_mem _, map_zero _⟩
    · have h : Ideal.Quotient.mk (Ideal.span {f}) (a * 1) = 0 := hzx.symm
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
      refine ⟨b • hypersurfaceVariable f,
        Submodule.smul_mem _ b (hypersurfaceVariable_mem f), ?_⟩
      refine ((hypersurfaceAlgebra f).d.map_smul b _).trans ?_
      rw [hypersurfaceAlgebra_d_variable, smul_smul, hb, mul_one]
    · rw [eq_zero_of_d_smul_hypersurfaceVariable hf hx0, zero_smul]
      exact ⟨0, zero_mem _, map_zero _⟩

/-- The graded pieces of $\bigoplus_jU_j$ are free if the $U_j$ are. -/
instance instFreeTotalGrading [∀ j, Module.Free Q (U j)] (n : ℤ) :
    Module.Free Q (totalGrading (Q := Q) U n) := by
  by_cases hn : ∃ j : ℕ, n = -(j : ℤ)
  · obtain ⟨j, rfl⟩ := hn
    refine Module.Free.of_equiv (LinearEquiv.ofBijective ((DirectSum.lof Q ℕ U j).codRestrict
      (totalGrading (Q := Q) U (-j)) fun u ↦ lof_mem_totalGrading (neg_neg _).symm u) ⟨?_, ?_⟩)
    · exact fun u v h ↦ DirectSum.of_injective j (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain rfl | ⟨i, u, hi, rfl⟩ := eq_zero_or_exists_eq_lof U hx
      · exact ⟨0, Subtype.ext (map_zero _)⟩
      · obtain rfl : i = j := by lia
        exact ⟨u, rfl⟩
  · have : Subsingleton (totalGrading (Q := Q) U n) := ⟨fun x y ↦ by
      have h (x : totalGrading (Q := Q) U n) : x = 0 := by
        obtain h | ⟨i, u, hi, -⟩ := eq_zero_or_exists_eq_lof U x.2
        · exact Subtype.ext h
        · exact absurd ⟨i, hi⟩ hn
      rw [h x, h y]⟩
    infer_instance

/-- The class of $a+by$ in $\widetilde A$ is $b\tilde y$. -/
theorem toUnitCokernel_hypersurface (a b : Q) :
    toUnitCokernel (hypersurfaceAlgebra f) (a • 1 + b • hypersurfaceVariable f) =
      b • toUnitCokernel (hypersurfaceAlgebra f) (hypersurfaceVariable f) := by
  rw [map_add, toUnitCokernel_smul_one, zero_add, map_smul]

variable (f) in
/-- The isomorphism $\widetilde A\cong Q$ for $A=Q[y\mid\partial(y)=f]$, with $\tilde y\mapsto1$. -/
noncomputable def unitCokernelEquiv :
    ((hypersurfaceAlgebra f).A ⧸ unitRange (hypersurfaceAlgebra f)) ≃ₗ[Q] Q :=
  LinearEquiv.ofLinearMap
    ((unitRange (hypersurfaceAlgebra f)).liftQ
      (show (hypersurfaceAlgebra f).A →ₗ[Q] Q from TrivSqZeroExt.sndHom Q Q) fun x hx ↦ by
        obtain ⟨r, rfl⟩ := mem_unitRange_iff.1 hx
        change r * 0 = 0
        rw [mul_zero])
    (LinearMap.toSpanSingleton Q _ (toUnitCokernel _ (hypersurfaceVariable f)))
    (LinearMap.ext_ring (by
      rw [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul]
      rfl))
    (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦
      ((toUnitCokernel_hypersurface _ _).symm.trans
        (congrArg (toUnitCokernel (hypersurfaceAlgebra f)) (dualNumber_eq x).symm))))

/-- The elements of $\widetilde A$ of degree `n` are multiples of $\tilde y$, and zero for
$n\neq-1$. -/
theorem unitCokernel_eq_of_mem {n : ℤ} {x : (unitCokernel (hypersurfaceAlgebra f)).M}
    (hx : x ∈ (unitCokernel (hypersurfaceAlgebra f)).grading n) :
    x = 0 ∨ n = -1 ∧ ∃ b : Q, x = b • toUnitCokernel _ (hypersurfaceVariable f) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain rfl | ⟨rfl, a, rfl⟩ | ⟨rfl, b, rfl⟩ := hypersurfaceAlgebra_eq_of_mem f ha
  · exact Or.inl (map_zero _)
  · exact Or.inl (toUnitCokernel_smul_one a)
  · exact Or.inr ⟨rfl, b, map_smul _ _ _⟩

/-- The homogeneous pieces of $\widetilde A=A/Q$ are free `Q`-modules, for
$A=Q[y\mid\partial(y)=f]$. -/
instance instFreeUnitCokernelGrading (n : ℤ) :
    Module.Free Q ((unitCokernel (hypersurfaceAlgebra f)).grading n) := by
  by_cases hn : n = -1
  · have h : (unitCokernel (hypersurfaceAlgebra f)).grading n = ⊤ := by
      refine eq_top_iff.2 fun x _ ↦ ?_
      obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨a, b, rfl⟩ := hypersurfaceAlgebra_exists_eq f a
      refine (toUnitCokernel_hypersurface a b).symm ▸ Submodule.smul_mem _ b ?_
      exact ⟨_, hn ▸ hypersurfaceVariable_mem f, rfl⟩
    exact Module.Free.of_equiv (((LinearEquiv.ofEq _ _ h).trans Submodule.topEquiv).trans
      (unitCokernelEquiv f)).symm
  · have : Subsingleton ((unitCokernel (hypersurfaceAlgebra f)).grading n) := ⟨fun x y ↦ by
      have h (x : (unitCokernel (hypersurfaceAlgebra f)).grading n) : x = 0 := by
        obtain h | ⟨h, -⟩ := unitCokernel_eq_of_mem x.2
        · exact Subtype.ext h
        · exact absurd h hn
      rw [h x, h y]⟩
    infer_instance

/-! ### The modules $\Sigma\widetilde A\otimes\dots\otimes\Sigma\widetilde A\otimes U$ -/

section Stages

variable (Y : LeftModule (hypersurfaceAlgebra f))

/-- The isomorphism $Y\cong\Sigma\widetilde A\otimes Y$, $w\mapsto\tilde y\otimes w$, for
$A=Q[y\mid\partial(y)=f]$. -/
noncomputable def stageEquiv : Y.M ≃ₗ[Q] (barStage Y).M :=
  (TensorProduct.lid Q Y.M).symm ≪≫ₗ (unitCokernelEquiv f).symm.rTensor Y.M

/-- For $A=Q[y\mid\partial(y)=f]$, the isomorphism $Y\cong\Sigma\widetilde A\otimes_QY$ sends `w` to
$\tilde y\otimes w$. -/
theorem stageEquiv_apply (w : Y.M) : stageEquiv Y w = stageMk Y (hypersurfaceVariable f) w :=
  congrArg (· ⊗ₜ[Q] w) (one_smul Q (toUnitCokernel _ (hypersurfaceVariable f)))

/-- The sign map $a\mapsto(-1)^{|a|}a$ of $Q[y\mid\partial(y)=f]$ sends `y` to $-y$. -/
theorem koszulSign_hypersurfaceVariable :
    koszulSign _ (hypersurfaceVariable f) = -hypersurfaceVariable f := by
  rw [koszulSign_of_mem (hypersurfaceVariable_mem f), Int.negOnePow_neg, Int.negOnePow_one,
    Units.val_neg, Units.val_one, neg_one_zsmul]

private theorem barStage_d_stageEquiv (w : Y.M) :
    (barStage Y).d (stageEquiv Y w) = stageEquiv Y (Y.d w) := by
  rw [stageEquiv_apply, stageEquiv_apply, barStage_d_stageMk, hypersurfaceAlgebra_d_variable,
    map_smul, LinearMap.smul_apply, stageMk_one, smul_zero, neg_zero, zero_sub,
    koszulSign_hypersurfaceVariable, map_neg, LinearMap.neg_apply, neg_neg]

private theorem hypersurfaceVariable_smul_stageEquiv (w : Y.M) :
    hypersurfaceVariable f • stageEquiv Y w = stageEquiv Y (hypersurfaceVariable f • w) := by
  rw [stageEquiv_apply, stageEquiv_apply, smul_stageMk, koszulSign_hypersurfaceVariable, neg_mul,
    hypersurfaceVariable_mul_self, neg_zero, map_zero, LinearMap.zero_apply, zero_sub, map_neg,
    LinearMap.neg_apply, neg_neg]

private theorem stageEquiv_mem {n : ℤ} {w : Y.M} (hw : w ∈ Y.grading (n + 2)) :
    stageEquiv Y w ∈ (barStage Y).grading n := by
  rw [stageEquiv_apply]
  have h := absModTmul_mem ((unitCokernel (hypersurfaceAlgebra f)).shift 1) Y.toBase (-2) (n + 2)
    (toUnitCokernel _ (hypersurfaceVariable f)) w
    (by rw [shift_grading]; exact ⟨_, hypersurfaceVariable_mem f, rfl⟩) hw
  rwa [show -2 + (n + 2) = n by ring] at h

/-- The elements of degree `n` of $\Sigma\widetilde A\otimes Y$. -/
theorem exists_stageEquiv_eq {n : ℤ} {x : (barStage Y).M} (hx : x ∈ (barStage Y).grading n) :
    ∃ w ∈ Y.grading (n + 2), stageEquiv Y w = x := by
  replace hx : x ∈ absModGrading ((unitCokernel (hypersurfaceAlgebra f)).shift 1) Y.toBase n := hx
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨w', hw', rfl⟩ := hy
    exact ⟨w + w', add_mem hw hw', map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨r • w, Submodule.smul_mem _ r hw, map_smul _ _ _⟩
  | mem x hx =>
    obtain ⟨i, j, a, w, ha, hw, rfl, rfl⟩ := hx
    replace ha : a ∈ (unitCokernel (hypersurfaceAlgebra f)).grading (i + 1) := ha
    obtain rfl | ⟨hi, b, rfl⟩ := unitCokernel_eq_of_mem ha
    · exact ⟨0, zero_mem _, (map_zero _).trans (TensorProduct.zero_tmul _ _).symm⟩
    · refine ⟨b • w, Submodule.smul_mem _ b ?_, ?_⟩
      · rwa [show i + j + 2 = j by lia]
      · rw [stageEquiv_apply]
        exact (TensorProduct.smul_tmul b _ w).symm

variable (W : LeftModule (hypersurfaceAlgebra f))

/-- The isomorphism $U\cong(\Sigma\widetilde A)^{\otimes p}\otimes U$,
$u\mapsto\tilde y\otimes\dots\otimes\tilde y\otimes u$, for $A=Q[y\mid\partial(y)=f]$. -/
noncomputable def stagesEquiv : ∀ p : ℕ, W.M ≃ₗ[Q] (barStages W p).M
  | 0 => LinearEquiv.refl Q W.M
  | p + 1 => (stagesEquiv p).trans (stageEquiv (barStages W p))

/-- The isomorphism $U\cong(\Sigma\widetilde A)^{\otimes(p+1)}\otimes U$ is the composite of the
isomorphism $U\cong(\Sigma\widetilde A)^{\otimes p}\otimes U$ with the isomorphism
$Y\cong\Sigma\widetilde A\otimes Y$ for $Y=(\Sigma\widetilde A)^{\otimes p}\otimes U$. -/
theorem stagesEquiv_succ (p : ℕ) (w : W.M) :
    stagesEquiv W (p + 1) w = stageEquiv (barStages W p) (stagesEquiv W p w) :=
  rfl

private theorem stagesEquiv_succ_eq_stagesMk (p : ℕ) (w : W.M) :
    stagesEquiv W (p + 1) w = stagesMk W p (hypersurfaceVariable f) (stagesEquiv W p w) :=
  stageEquiv_apply _ _

/-- For $A=Q[y\mid\partial(y)=f]$, the isomorphism
$U\cong(\Sigma\widetilde A)^{\otimes p}\otimes U$,
$w\mapsto\tilde y\otimes\dots\otimes\tilde y\otimes w$, commutes with the differentials. -/
theorem barStages_d_stagesEquiv (p : ℕ) (w : W.M) :
    (barStages W p).d (stagesEquiv W p w) = stagesEquiv W p (W.d w) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [stagesEquiv_succ, stagesEquiv_succ, ← ih]
    exact barStage_d_stageEquiv _ _

/-- For $A=Q[y\mid\partial(y)=f]$, the isomorphism
$U\cong(\Sigma\widetilde A)^{\otimes p}\otimes U$,
$w\mapsto\tilde y\otimes\dots\otimes\tilde y\otimes w$, commutes with the action of `y`. -/
theorem hypersurfaceVariable_smul_stagesEquiv (p : ℕ) (w : W.M) :
    hypersurfaceVariable f • stagesEquiv W p w = stagesEquiv W p (hypersurfaceVariable f • w) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [stagesEquiv_succ, stagesEquiv_succ, ← ih]
    exact hypersurfaceVariable_smul_stageEquiv _ _

/-- For $A=Q[y\mid\partial(y)=f]$, the isomorphism
$U\cong(\Sigma\widetilde A)^{\otimes p}\otimes U$,
$w\mapsto\tilde y\otimes\dots\otimes\tilde y\otimes w$, lowers the degree by $2p$. -/
theorem stagesEquiv_mem (p : ℕ) {n : ℤ} {w : W.M} (hw : w ∈ W.grading (n + 2 * p)) :
    stagesEquiv W p w ∈ (barStages W p).grading n := by
  induction p generalizing n with
  | zero => rwa [Nat.cast_zero, mul_zero, add_zero] at hw
  | succ p ih =>
    refine stageEquiv_mem _ (ih ?_)
    rwa [show n + 2 + 2 * (p : ℤ) = n + 2 * ((p + 1 : ℕ) : ℤ) by push_cast; ring]

/-- For $A=Q[y\mid\partial(y)=f]$, every element of degree `n` of
$(\Sigma\widetilde A)^{\otimes p}\otimes U$ is $\tilde y\otimes\dots\otimes\tilde y\otimes w$ for an
element `w` of `U` of degree $n+2p$. -/
theorem exists_stagesEquiv_eq (p : ℕ) {n : ℤ} {x : (barStages W p).M}
    (hx : x ∈ (barStages W p).grading n) : ∃ w ∈ W.grading (n + 2 * p), stagesEquiv W p w = x := by
  induction p generalizing n with
  | zero => exact ⟨x, by rwa [Nat.cast_zero, mul_zero, add_zero], rfl⟩
  | succ p ih =>
    obtain ⟨y, hy, rfl⟩ := exists_stageEquiv_eq (barStages W p) hx
    obtain ⟨w, hw, rfl⟩ := ih hy
    refine ⟨w, ?_, rfl⟩
    rwa [show n + 2 * ((p + 1 : ℕ) : ℤ) = n + 2 + 2 * (p : ℤ) by push_cast; ring]

/-- The element $r\otimes\tilde y\otimes\dots\otimes\tilde y\otimes u$ of $F(A,U)$. -/
noncomputable def dividedMk (p : ℕ) (r : Q ⧸ Ideal.span {f}) :
    W.M →ₗ[Q] BarCarrier (augmentationModule (hypersurfaceAugmentation f)) W :=
  barMk _ W p ∘ₗ TensorProduct.mk Q _ _
    (show (augmentationModule (hypersurfaceAugmentation f)).M from r) ∘ₗ
      (stagesEquiv W p).toLinearMap

/-- The element $r\otimes\tilde y\otimes\dots\otimes\tilde y\otimes w$ of $F(A,U)$, with `p` factors
$\tilde y$, is the element of the `p`-th summand given by `r` and the image of `w` under
$U\cong(\Sigma\widetilde A)^{\otimes p}\otimes U$. -/
theorem dividedMk_apply (p : ℕ) (r : Q ⧸ Ideal.span {f}) (w : W.M) :
    dividedMk W p r w = barMk _ W p
      ((show (augmentationModule (hypersurfaceAugmentation f)).M from r) ⊗ₜ stagesEquiv W p w) :=
  rfl

/-- For `r` and `s` in $R=Q/(f)$, the product of `s` and the element
$r\otimes\tilde y\otimes\dots\otimes\tilde y\otimes w$ of $F(A,U)$ is
$sr\otimes\tilde y\otimes\dots\otimes\tilde y\otimes w$. -/
theorem smul_dividedMk (p : ℕ) (s r : Q ⧸ Ideal.span {f}) (w : W.M) :
    s • dividedMk W p r w = dividedMk W p (s * r) w :=
  (smul_barMk_augmentationModule _ W p s _).trans (congrArg (barMk _ W p)
    (TensorProduct.smul_tmul' s _ _))

/-- The elements $r\otimes\tilde y\otimes\dots\otimes\tilde y\otimes w$ of $F(A,U)$ are killed by
`f`. -/
theorem smul_dividedMk_eq_zero (p : ℕ) (r : Q ⧸ Ideal.span {f}) (w : W.M) :
    f • dividedMk W p r w = 0 := by
  have h : f • (show (augmentationModule (hypersurfaceAugmentation f)).M from r) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {f}) f * r = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f), zero_mul]
  rw [dividedMk_apply, ← map_smul, TensorProduct.smul_tmul', h, TensorProduct.zero_tmul, map_zero]

/-- The part $\partial'$ of the differential of $F(A,U)$ sends
$r\otimes\tilde y\otimes\dots\otimes\tilde y\otimes w$ to $r\otimes\tilde y\otimes\dots\otimes\tilde
y\otimes\partial w$. -/
theorem barD'_dividedMk (p : ℕ) (r : Q ⧸ Ideal.span {f}) (w : W.M) :
    barD' _ W (dividedMk W p r w) = dividedMk W p r (W.d w) := by
  rw [dividedMk_apply, dividedMk_apply, barD'_barMk, tensorD_tmul, augmentationModule_d,
    LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add, absKoszulSign_augmentationModule,
    ← barStages_d_stagesEquiv]

/-- The differential of $F(A,U)$ sends the element $r\otimes w$ of the summand $R\otimes_QU$ to
$r\otimes\partial w$. -/
theorem barD_dividedMk_zero (r : Q ⧸ Ideal.span {f}) (w : W.M) :
    barD _ W (dividedMk W 0 r w) = dividedMk W 0 r (W.d w) := by
  rw [barD, LinearMap.add_apply, barD'_dividedMk, dividedMk_apply W 0 r w, barD''_barMk_zero,
    add_zero]

/-- Write $[r,w]_p$ for the element $r\otimes\tilde y\otimes\dots\otimes\tilde y\otimes w$ of
$F(A,U)$ with `p` factors $\tilde y$. The differential of $F(A,U)$ sends $[r,w]_{p+1}$ to
$[r,\partial w]_{p+1}-[r,yw]_p$. -/
theorem barD_dividedMk_succ (p : ℕ) (r : Q ⧸ Ideal.span {f}) (w : W.M) :
    barD _ W (dividedMk W (p + 1) r w) =
      dividedMk W (p + 1) r (W.d w) - dividedMk W p r (hypersurfaceVariable f • w) := by
  rw [barD, LinearMap.add_apply, barD'_dividedMk, dividedMk_apply W (p + 1) r w,
    barD''_barMk_succ, stagesEquiv_succ_eq_stagesMk, sub_eq_add_neg]
  refine congrArg₂ (· + ·) rfl ?_
  refine (congrArg (barMk _ W p) (stagesBoundary_tmul _ W p _ _ _)).trans ?_
  have h : MulOpposite.op (hypersurfaceVariable f) •
      (show (augmentationModule (hypersurfaceAugmentation f)).M from r) = 0 := by
    change r * Ideal.Quotient.mk (Ideal.span {f}) 0 = 0
    rw [map_zero, mul_zero]
  rw [absKoszulSign_augmentationModule, h, TensorProduct.zero_tmul, zero_sub, map_neg,
    hypersurfaceVariable_smul_stagesEquiv, dividedMk_apply]

/-- For `w` of degree $n+2p$, the element $r\otimes\tilde y\otimes\dots\otimes\tilde y\otimes w$ of
$F(A,U)$ with `p` factors $\tilde y$ has degree `n`. -/
theorem dividedMk_mem (p : ℕ) (r : Q ⧸ Ideal.span {f}) {n : ℤ} {w : W.M}
    (hw : w ∈ W.grading (n + 2 * p)) :
    dividedMk W p r w ∈ barGrading (augmentationModule (hypersurfaceAugmentation f)) W n := by
  refine barMk_mem _ W ?_
  have h := absModTmul_mem (augmentationModule (hypersurfaceAugmentation f))
    (barStages W p).toBase 0 n r _ ((degreeZeroGrading_zero Q (Q ⧸ Ideal.span {f})).ge trivial)
    (stagesEquiv_mem W p hw)
  rwa [zero_add] at h

/-- The elements of degree `n` of $F(A,U)$ are sums of elements
$1\otimes\tilde y\otimes\dots\otimes\tilde y\otimes u$. -/
theorem barGrading_le_of_dividedMk {n : ℤ}
    {S : Submodule Q (BarCarrier (augmentationModule (hypersurfaceAugmentation f)) W)}
    (h : ∀ (p : ℕ) (w : W.M), w ∈ W.grading (n + 2 * p) → dividedMk W p 1 w ∈ S) :
    barGrading (augmentationModule (hypersurfaceAugmentation f)) W n ≤ S := by
  refine barGrading_le_comap (f := LinearMap.id) fun p i j r y hr hy hij ↦ ?_
  obtain ⟨w, hw, rfl⟩ := exists_stagesEquiv_eq W p hy
  by_cases hi : i = 0
  · obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (show Q ⧸ Ideal.span {f} from r)
    have hr1 : r = q • (show (augmentationModule (hypersurfaceAugmentation f)).M from
        (1 : Q ⧸ Ideal.span {f})) := hq.symm.trans (Algebra.algebraMap_eq_smul_one q)
    have hq' : barMk (augmentationModule (hypersurfaceAugmentation f)) W p
        (r ⊗ₜ stagesEquiv W p w) = dividedMk W p 1 (q • w) := by
      rw [hr1, map_smul, dividedMk_apply, ← TensorProduct.smul_tmul', map_smul]
    change barMk _ W p (r ⊗ₜ stagesEquiv W p w) ∈ S
    rw [hq']
    refine h p _ (Submodule.smul_mem _ q ?_)
    rwa [show n + 2 * (p : ℤ) = j + 2 * p by lia]
  · have hr0 : r = 0 := (Submodule.mem_bot Q).1
      ((degreeZeroGrading_eq_bot Q (Q ⧸ Ideal.span {f}) hi).le hr)
    change barMk _ W p (r ⊗ₜ stagesEquiv W p w) ∈ S
    rw [hr0, TensorProduct.zero_tmul, map_zero]
    exact zero_mem _

end Stages

/-! ### The identification with the complex `G` -/

section Exact

/-- Exactness of a resolution is transported along isomorphisms of its terms which commute with the
differentials and the augmentations. -/
private theorem exact_of_linearEquiv {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    {X Y : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module S (X n)] [∀ n, AddCommGroup (Y n)]
    [∀ n, Module S (Y n)] (e : ∀ n, X n ≃ₗ[S] Y n) {D : ∀ n, X (n + 1) →ₗ[S] X n}
    {D' : ∀ n, Y (n + 1) →ₗ[S] Y n} (he : ∀ n x, e n (D n x) = D' n (e (n + 1) x))
    {η : X 0 →ₗ[S] M} {η' : Y 0 →ₗ[S] M} (hη : ∀ x, η' (e 0 x) = η x)
    (h : ∀ n, LinearMap.range (D (n + 1)) = LinearMap.ker (D n))
    (h₀ : LinearMap.range (D 0) = LinearMap.ker η) (hs : Function.Surjective η) :
    (∀ n, LinearMap.range (D' (n + 1)) = LinearMap.ker (D' n)) ∧
      LinearMap.range (D' 0) = LinearMap.ker η' ∧ Function.Surjective η' := by
  have hD (n : ℕ) : D' n ∘ₗ e (n + 1) = e n ∘ₗ D n := LinearMap.ext fun x ↦ (he n x).symm
  refine ⟨fun n ↦ (LinearMap.exact_iff.1 <| Function.Exact.of_ladder_linearEquiv_of_exact
      (hD (n + 1)) (hD n) (LinearMap.exact_iff.2 (h n).symm)).symm,
    (LinearMap.exact_iff.1 <| Function.Exact.of_ladder_linearEquiv_of_exact
      (e₃ := LinearEquiv.refl S M) (hD 0) (LinearMap.ext hη)
      (LinearMap.exact_iff.2 h₀.symm)).symm, fun m ↦ ?_⟩
  obtain ⟨x, hx⟩ := hs m
  exact ⟨e 0 x, (hη x).trans hx⟩

end Exact

section Shamash

open ChainComplex.Shamash

variable (del : ∀ j, U (j + 1) →ₗ[Q] U j) (sig : ∀ j, U j →ₗ[Q] U (j + 1))
  (hdd : ∀ j, del j ∘ₗ del (j + 1) = 0) (hss : ∀ j, sig (j + 1) ∘ₗ sig j = 0)
  (hds0 : del 0 ∘ₗ sig 0 = f • LinearMap.id)
  (hds : ∀ j, del (j + 1) ∘ₗ sig (j + 1) + sig j ∘ₗ del j = f • LinearMap.id)

local notation "W" => hypersurfaceModule del sig hdd hss hds0 hds
local notation "F" => BarCarrier (augmentationModule (hypersurfaceAugmentation f)) W

/-- The inclusion of $U_j$ in the module $U=\bigoplus_jU_j$. -/
noncomputable def moduleIncl (j : ℕ) : U j →ₗ[Q] (W).M :=
  DirectSum.lof Q ℕ U j

/-- The elements of the summand $U_j$ of the differential graded module $U=\bigoplus_jU_j$ have
degree `-j`. -/
theorem moduleIncl_mem (j : ℕ) (u : U j) :
    moduleIncl del sig hdd hss hds0 hds j u ∈ (W).grading (-j) :=
  lof_mem_totalGrading (neg_neg _).symm u

/-- A homogeneous element of degree `n` of the differential graded module $U=\bigoplus_jU_j$ is
zero, or it is an element of $U_j$ for some `j` with $n=-j$. -/
theorem exists_moduleIncl_eq {n : ℤ} {w : (W).M} (hw : w ∈ (W).grading n) :
    w = 0 ∨ ∃ (j : ℕ) (u : U j), n = -(j : ℤ) ∧ w = moduleIncl del sig hdd hss hds0 hds j u :=
  eq_zero_or_exists_eq_lof U hw

/-- The differential of the differential graded module $U=\bigoplus_jU_j$ is zero on $U_0$. -/
theorem d_moduleIncl_zero (u : U 0) :
    (W).d (moduleIncl del sig hdd hss hds0 hds 0 u) = 0 :=
  totalDel_lof_zero del u

/-- On the summand $U_{j+1}$, the differential of the differential graded module $U=\bigoplus_jU_j$
is the given map $\partial\colon U_{j+1}\to U_j$. -/
theorem d_moduleIncl_succ (j : ℕ) (u : U (j + 1)) :
    (W).d (moduleIncl del sig hdd hss hds0 hds (j + 1) u) =
      moduleIncl del sig hdd hss hds0 hds j (del j u) :=
  totalDel_lof_succ del j u

/-- The generator `y` of $Q[y\mid\partial(y)=f]$ acts on the summand $U_j$ of $U=\bigoplus_jU_j$ as
the given map $\sigma\colon U_j\to U_{j+1}$. -/
theorem hypersurfaceVariable_smul_moduleIncl (j : ℕ) (u : U j) :
    hypersurfaceVariable f • moduleIncl del sig hdd hss hds0 hds j u =
      moduleIncl del sig hdd hss hds0 hds (j + 1) (sig j u) :=
  (LinearMap.congr_fun (hypersurfaceAction_variable sig hss) _).trans (totalSig_lof sig j u)

/-- The map $\bigoplus_jU_j\to\prod_jU_j/fU_j$. -/
noncomputable def reductionPi : (W).M →ₗ[Q] ∀ j, Reduction f U j :=
  LinearMap.pi fun j ↦
    (Submodule.mkQ (Ideal.span {f} • (⊤ : Submodule Q (U j)))) ∘ₗ DirectSum.component Q ℕ U j

/-- The map $\bigoplus_jU_j\to\prod_jU_j/fU_j$ sends an element `u` of $U_j$ to the family with the
class of `u` in the component `j` and zero elsewhere. -/
theorem reductionPi_moduleIncl (j : ℕ) (u : U j) :
    reductionPi del sig hdd hss hds0 hds (moduleIncl del sig hdd hss hds0 hds j u) =
      Pi.single j (Submodule.Quotient.mk u : Reduction f U j) := by
  refine funext fun i ↦ ?_
  change (Submodule.Quotient.mk (DirectSum.lof Q ℕ U j u i) : Reduction f U i) =
    Pi.single (M := Reduction f U) j (Submodule.Quotient.mk u) i
  by_cases hi : i = j
  · subst hi
    rw [DirectSum.lof_apply, Pi.single_eq_same]
  · have h : DirectSum.lof Q ℕ U j u i = 0 := DirectSum.of_eq_of_ne _ _ _ hi
    rw [h, Pi.single_eq_of_ne hi]
    exact Submodule.Quotient.mk_zero _

/-- The map $R\otimes_QU\to\prod_jU_j/fU_j$. -/
noncomputable def tensorReduction :
    (augmentationModule (hypersurfaceAugmentation f)).M ⊗[Q] (W).M →ₗ[Q ⧸ Ideal.span {f}]
      ∀ j, Reduction f U j :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.mk₂' (Q ⧸ Ideal.span {f}) Q
      (fun r w ↦ (show Q ⧸ Ideal.span {f} from r) • reductionPi del sig hdd hss hds0 hds w)
      (fun _ _ _ ↦ add_smul _ _ _) (fun _ _ _ ↦ mul_smul _ _ _)
      (fun _ _ _ ↦ by rw [map_add, smul_add]) fun _ _ _ ↦ by rw [map_smul, smul_comm])

/-- The map from $F(A,U)$ to $\prod_jU_j/fU_j$ which maps
$r\otimes\tilde y\otimes\dots\otimes\tilde y\otimes u$, with `p` factors $\tilde y$, to
$(-1)^pru$. -/
noncomputable def toShamash : F →ₗ[Q ⧸ Ideal.span {f}] ∀ j, Reduction f U j :=
  DirectSum.toModule _ (ULift.{u} ℕ) _ fun p ↦
    ((-1 : Q ⧸ Ideal.span {f}) ^ p.down) • (tensorReduction del sig hdd hss hds0 hds ∘ₗ
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (Q ⧸ Ideal.span {f}) _)
        (stagesEquiv W p.down).symm).toLinearMap)

/-- The map $F(A,U)\to\prod_jU_j/fU_j$ sends $r\otimes\tilde y\otimes\dots\otimes\tilde y\otimes w$,
with `p` factors $\tilde y$, to $(-1)^pr$ times the family of the classes of the components of
`w`. -/
theorem toShamash_dividedMk (p : ℕ) (r : Q ⧸ Ideal.span {f}) (w : (W).M) :
    toShamash del sig hdd hss hds0 hds (dividedMk W p r w) =
      ((-1 : Q ⧸ Ideal.span {f}) ^ p) • r • reductionPi del sig hdd hss hds0 hds w := by
  refine (DirectSum.toModule_lof (Q ⧸ Ideal.span {f}) (⟨p⟩ : ULift.{u} ℕ) _).trans ?_
  refine congrArg (fun z : ∀ j, Reduction f U j ↦ ((-1 : Q ⧸ Ideal.span {f}) ^ p) • z) ?_
  exact congrArg (fun z : (W).M ↦ r • reductionPi del sig hdd hss hds0 hds z)
    ((stagesEquiv W p).symm_apply_apply w)

/-- The map $U_j/fU_j\to F(A,U)$, $u\mapsto(-1)^p\otimes\tilde y\otimes\dots\otimes\tilde y\otimes
u$, with `p` factors $\tilde y$. -/
noncomputable def ofReduction (p j : ℕ) : Reduction f U j →ₗ[Q ⧸ Ideal.span {f}] F :=
  LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    (Submodule.liftQ _ (dividedMk W p ((-1) ^ p) ∘ₗ moduleIncl del sig hdd hss hds0 hds j) (by
      rw [Submodule.ideal_span_singleton_smul]
      rintro _ ⟨x, -, rfl⟩
      refine (map_smul (dividedMk W p ((-1) ^ p) ∘ₗ
        moduleIncl del sig hdd hss hds0 hds j) f x).trans ?_
      exact smul_dividedMk_eq_zero W p _ _))

/-- The map $U_j/fU_j\to F(A,U)$ of index `p` sends the class of `u` to
$(-1)^p\otimes\tilde y\otimes\dots\otimes\tilde y\otimes u$, with `p` factors $\tilde y$. -/
theorem ofReduction_mk (p j : ℕ) (u : U j) :
    ofReduction del sig hdd hss hds0 hds p j (Submodule.Quotient.mk u) =
      dividedMk W p ((-1) ^ p) (moduleIncl del sig hdd hss hds0 hds j u) :=
  rfl

/-- The inverse of `toShamash` in degree `n`. -/
noncomputable def ofShamash (n : ℕ) : (∀ j, Reduction f U j) →ₗ[Q ⧸ Ideal.span {f}] F :=
  ∑ j ∈ Finset.range (n + 1), if (n + j) % 2 = 0 then
    ofReduction del sig hdd hss hds0 hds ((n - j) / 2) j ∘ₗ LinearMap.proj j else 0

/-- For `u` in $U_j$, the map $F(A,U)\to\prod_jU_j/fU_j$ sends
$r\otimes\tilde y\otimes\dots\otimes\tilde y\otimes u$, with `p` factors $\tilde y$, to the family
with $(-1)^pr$ times the class of `u` in the component `j` and zero elsewhere. -/
theorem toShamash_dividedMk_moduleIncl (p j : ℕ) (r : Q ⧸ Ideal.span {f}) (u : U j) :
    toShamash del sig hdd hss hds0 hds
        (dividedMk W p r (moduleIncl del sig hdd hss hds0 hds j u)) =
      Pi.single j ((((-1) ^ p) * r) • (Submodule.Quotient.mk u : Reduction f U j)) := by
  rw [toShamash_dividedMk, reductionPi_moduleIncl, smul_smul]
  exact (Pi.single_smul j _ _).symm

private theorem toShamash_ofReduction (p j : ℕ) (x : Reduction f U j) :
    toShamash del sig hdd hss hds0 hds (ofReduction del sig hdd hss hds0 hds p j x) =
      Pi.single j x := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [ofReduction_mk, toShamash_dividedMk_moduleIncl, ← mul_pow, neg_mul_neg, one_mul, one_pow,
    one_smul]

/-- The map $\prod_jU_j/fU_j\to F(A,U)$ of index `n` sends a family `g` to the sum, over the
$j\le n$ with $j\equiv n\bmod2$, of the images of $g_j$ under the maps $U_j/fU_j\to F(A,U)$ of index
$(n-j)/2$. -/
theorem ofShamash_apply (n : ℕ) (g : ∀ j, Reduction f U j) :
    ofShamash del sig hdd hss hds0 hds n g = ∑ j ∈ Finset.range (n + 1), if (n + j) % 2 = 0 then
      ofReduction del sig hdd hss hds0 hds ((n - j) / 2) j (g j) else 0 := by
  rw [ofShamash, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- The composite $G_n\to F(A,U)\to\prod_jU_j/fU_j$ is the inclusion of $G_n$. -/
theorem toShamash_ofShamash {n : ℕ} {g : ∀ j, Reduction f U j}
    (hg : g ∈ ChainComplex.Shamash.grade (Q ⧸ Ideal.span {f}) (Reduction f U) n) :
    toShamash del sig hdd hss hds0 hds (ofShamash del sig hdd hss hds0 hds n g) = g := by
  rw [ofShamash_apply, map_sum]
  refine funext fun i ↦ ?_
  rw [Finset.sum_apply]
  have h (j : ℕ) : toShamash del sig hdd hss hds0 hds (if (n + j) % 2 = 0 then
      ofReduction del sig hdd hss hds0 hds ((n - j) / 2) j (g j) else 0) i =
        if (n + j) % 2 = 0 then Pi.single (M := Reduction f U) j (g j) i else 0 := by
    split_ifs
    · rw [toShamash_ofReduction]
    · rw [map_zero, Pi.zero_apply]
  simp only [h]
  by_cases hi : i ≤ n ∧ (n + i) % 2 = 0
  · rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [Pi.single_eq_of_ne (Ne.symm hj), ite_self])
      (fun hi' ↦ absurd (Finset.mem_range.2 (by lia)) hi'), ite_eq_left hi.2, Pi.single_eq_same]
  · rw [hg i hi]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    by_cases hij : j = i
    · subst hij
      rw [ite_eq_right fun h' ↦ hi ⟨by simpa [Nat.lt_succ_iff] using hj, h'⟩]
    · rw [Pi.single_eq_of_ne (Ne.symm hij), ite_self]

/-- For $n=2p+j$, the map $U_j/fU_j\to F(A,U)$ of index `p` takes its values in the term
$F_n(A,U)$. -/
theorem ofReduction_mem (p j : ℕ) (x : Reduction f U j) {n : ℕ} (h : n = 2 * p + j) :
    ofReduction del sig hdd hss hds0 hds p j x ∈
      resolutionTerm (hypersurfaceAugmentation f) W n := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (mem_resolutionTerm _ W).2 (dividedMk_mem W p _ ?_)
  have h' := moduleIncl_mem del sig hdd hss hds0 hds j u
  rwa [show -(j : ℤ) = -(n : ℤ) + 2 * p by lia] at h'

/-- The map $\prod_jU_j/fU_j\to F(A,U)$ of index `n` takes its values in the term $F_n(A,U)$. -/
theorem ofShamash_mem (n : ℕ) (g : ∀ j, Reduction f U j) :
    ofShamash del sig hdd hss hds0 hds n g ∈ resolutionTerm (hypersurfaceAugmentation f) W n := by
  rw [ofShamash_apply]
  refine Submodule.sum_mem _ fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  split_ifs with h
  · exact ofReduction_mem del sig hdd hss hds0 hds _ j _ (by lia)
  · exact zero_mem _

/-- An element of $F_n(A,U)$ is a sum of elements $1\otimes\tilde y\otimes\dots\otimes\tilde
y\otimes u$ with `u` in $U_j$ and $2p+j=n$. -/
theorem resolutionTerm_le {n : ℕ} {S : Submodule Q F}
    (h : ∀ (p j : ℕ) (u : U j), n = 2 * p + j →
      dividedMk W p 1 (moduleIncl del sig hdd hss hds0 hds j u) ∈ S) :
    ∀ x ∈ resolutionTerm (hypersurfaceAugmentation f) W n, x ∈ S := by
  refine fun x hx ↦ barGrading_le_of_dividedMk W (fun p w hw ↦ ?_) ((mem_resolutionTerm _ W).1 hx)
  obtain rfl | ⟨j, u, hj, rfl⟩ := exists_moduleIncl_eq del sig hdd hss hds0 hds hw
  · rw [map_zero]
    exact zero_mem _
  · exact h p j u (by lia)

/-- The map $F(A,U)\to\prod_jU_j/fU_j$ sends the term $F_n(A,U)$ to the term $G_n$. -/
theorem toShamash_mem {n : ℕ} {x : F}
    (hx : x ∈ resolutionTerm (hypersurfaceAugmentation f) W n) :
    toShamash del sig hdd hss hds0 hds x ∈ ChainComplex.Shamash.grade (Q ⧸ Ideal.span {f})
      (Reduction f U) n := by
  refine resolutionTerm_le del sig hdd hss hds0 hds
    (S := ((ChainComplex.Shamash.grade (Q ⧸ Ideal.span {f}) (Reduction f U) n).comap
      (toShamash del sig hdd hss hds0 hds)).restrictScalars Q) (fun p j u hj i hi ↦ ?_) x hx
  rw [toShamash_dividedMk_moduleIncl, Pi.single_eq_of_ne (by rintro rfl; exact hi (by lia))]

/-- The composite $F_n(A,U)\to G_n\to F(A,U)$ is the inclusion of $F_n(A,U)$. -/
theorem ofShamash_toShamash {n : ℕ} {x : F}
    (hx : x ∈ resolutionTerm (hypersurfaceAugmentation f) W n) :
    ofShamash del sig hdd hss hds0 hds n (toShamash del sig hdd hss hds0 hds x) = x := by
  suffices h : x ∈ LinearMap.eqLocus ((ofShamash del sig hdd hss hds0 hds n ∘ₗ
      toShamash del sig hdd hss hds0 hds).restrictScalars Q) LinearMap.id from h
  refine resolutionTerm_le del sig hdd hss hds0 hds (fun p j u hj ↦ ?_) x hx
  change ofShamash del sig hdd hss hds0 hds n (toShamash del sig hdd hss hds0 hds
    (dividedMk W p 1 (moduleIncl del sig hdd hss hds0 hds j u))) = _
  rw [toShamash_dividedMk_moduleIncl, ofShamash_apply, Finset.sum_eq_single j (fun i _ hi ↦ by
      rw [Pi.single_eq_of_ne hi, map_zero, ite_self])
    (fun hj' ↦ absurd (Finset.mem_range.2 (by lia)) hj'), ite_eq_left (by lia), Pi.single_eq_same,
    show (n - j) / 2 = p by lia, map_smul, ofReduction_mk, smul_dividedMk, mul_one, ← mul_pow,
    neg_mul_neg, one_mul, one_pow, LinearMap.id_apply]

/-- The identification of $F(A,U)$ with `G` commutes with the differentials. -/
theorem toShamash_barD {n : ℕ} {x : F}
    (hx : x ∈ resolutionTerm (hypersurfaceAugmentation f) W (n + 1)) :
    toShamash del sig hdd hss hds0 hds (barD _ W x) =
      truncate (Q ⧸ Ideal.span {f}) (Reduction f U) n
        (totalD (fun j ↦ reduceMap f (del j)) (fun j ↦ reduceMap f (sig j))
          (toShamash del sig hdd hss hds0 hds x)) := by
  have hmk {i j : ℕ} (φ : U i →ₗ[Q] U j) (c : Q ⧸ Ideal.span {f}) (u : U i) :
      reduceMap f φ (c • Submodule.Quotient.mk u) = c • Submodule.Quotient.mk (φ u) :=
    map_smul _ _ _
  suffices h : x ∈ LinearMap.eqLocus
      ((toShamash del sig hdd hss hds0 hds).restrictScalars Q ∘ₗ barD _ W)
      ((truncate (Q ⧸ Ideal.span {f}) (Reduction f U) n ∘ₗ
        totalD (fun j ↦ reduceMap f (del j)) (fun j ↦ reduceMap f (sig j)) ∘ₗ
          toShamash del sig hdd hss hds0 hds).restrictScalars Q) from h
  refine resolutionTerm_le del sig hdd hss hds0 hds (fun p j u hj ↦ ?_) x hx
  change toShamash del sig hdd hss hds0 hds (barD _ W
      (dividedMk W p 1 (moduleIncl del sig hdd hss hds0 hds j u))) =
    truncate (Q ⧸ Ideal.span {f}) (Reduction f U) n
      (totalD (fun j ↦ reduceMap f (del j)) (fun j ↦ reduceMap f (sig j))
        (toShamash del sig hdd hss hds0 hds
          (dividedMk W p 1 (moduleIncl del sig hdd hss hds0 hds j u))))
  rw [toShamash_dividedMk_moduleIncl]
  rcases p with _ | p
  · obtain rfl : j = n + 1 := by lia
    rw [barD_dividedMk_zero, d_moduleIncl_succ, toShamash_dividedMk_moduleIncl, totalD_single_succ,
      map_add, truncate_single_of_le le_rfl, truncate_single_of_lt (by lia), add_zero, hmk]
  · have hneg : ((-1 : Q ⧸ Ideal.span {f}) ^ (p + 1)) = -(-1) ^ p := by rw [pow_succ, mul_neg_one]
    rw [barD_dividedMk_succ, map_sub, hypersurfaceVariable_smul_moduleIncl,
      toShamash_dividedMk_moduleIncl]
    rcases j with _ | j
    · rw [d_moduleIncl_zero, map_zero, map_zero, zero_sub, totalD_single_zero,
        truncate_single_of_le (by lia), hmk, hneg, neg_mul, neg_smul, Pi.single_neg]
    · rw [d_moduleIncl_succ, toShamash_dividedMk_moduleIncl, totalD_single_succ, map_add,
        truncate_single_of_le (by lia), truncate_single_of_le (by lia), hmk, hmk, hneg, neg_mul,
        neg_smul, neg_smul, Pi.single_neg, Pi.single_neg, sub_eq_add_neg]

/-- The isomorphism $F_n(A,U)\cong G_n$. -/
noncomputable def shamashEquiv (n : ℕ) :
    resolutionTerm (hypersurfaceAugmentation f) W n ≃ₗ[Q ⧸ Ideal.span {f}]
      ChainComplex.Shamash.grade (Q ⧸ Ideal.span {f}) (Reduction f U) n :=
  LinearEquiv.ofLinearMap
    ((toShamash del sig hdd hss hds0 hds).restrict fun _ hx ↦
      toShamash_mem del sig hdd hss hds0 hds hx)
    ((ofShamash del sig hdd hss hds0 hds n).restrict fun g _ ↦
      ofShamash_mem del sig hdd hss hds0 hds n g)
    (LinearMap.ext fun g ↦ Subtype.ext (toShamash_ofShamash del sig hdd hss hds0 hds g.2))
    (LinearMap.ext fun x ↦ Subtype.ext (ofShamash_toShamash del sig hdd hss hds0 hds x.2))

/-- The isomorphisms commute with the differentials. -/
theorem shamashEquiv_resolutionD (n : ℕ)
    (x : resolutionTerm (hypersurfaceAugmentation f) W (n + 1)) :
    shamashEquiv del sig hdd hss hds0 hds n (resolutionD _ W n x) =
      ChainComplex.Shamash.d (fun j ↦ reduceMap f (del j)) (fun j ↦ reduceMap f (sig j)) n
        (shamashEquiv del sig hdd hss hds0 hds (n + 1) x) :=
  Subtype.ext (toShamash_barD del sig hdd hss hds0 hds x.2)

variable {M : Type u} [AddCommGroup M] [Module Q M] [Module (Q ⧸ Ideal.span {f}) M]
  [IsScalarTower Q (Q ⧸ Ideal.span {f}) M] (ε : U 0 →ₗ[Q] M) (hε : ε ∘ₗ del 0 = 0)

/-- The map $\bigoplus_jU_j\to M$ which is `ε` on $U_0$ and zero on the $U_j$ with $j>0$. -/
noncomputable def totalAugmentation : (⨁ j, U j) →ₗ[Q] M :=
  DirectSum.toModule Q ℕ _ fun
    | 0 => ε
    | _ + 1 => 0

/-- The augmentation $\bigoplus_jU_j\to M$ given by $\varepsilon\colon U_0\to M$ is $\varepsilon$ on
$U_0$. -/
theorem totalAugmentation_lof_zero (u : U 0) :
    totalAugmentation ε (DirectSum.lof Q ℕ U 0 u) = ε u :=
  DirectSum.toModule_lof Q 0 _

/-- The augmentation $\bigoplus_jU_j\to M$ given by $\varepsilon\colon U_0\to M$ is zero on each
summand $U_{j+1}$. -/
theorem totalAugmentation_lof_succ (j : ℕ) (u : U (j + 1)) :
    totalAugmentation ε (DirectSum.lof Q ℕ U (j + 1) u) = 0 :=
  DirectSum.toModule_lof Q (j + 1) _

/-- The element `f` annihilates every module over $Q/(f)$. -/
theorem smul_eq_zero_of_module_quotient (m : M) : f • m = 0 := by
  rw [← algebraMap_smul (Q ⧸ Ideal.span {f}) f m, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f), zero_smul]

/-- The augmentation $\bigoplus_jU_j\to M$ is linear over $A=Q[y\mid\partial(y)=f]$, which acts on
the $Q/(f)$-module `M` through the augmentation $A\to Q/(f)$. -/
theorem totalAugmentation_action (a : (hypersurfaceAlgebra f).A) (x : ⨁ j, U j) :
    totalAugmentation ε (hypersurfaceAction (f := f) sig hss a x) =
      (hypersurfaceAugmentation f).toAlgebraHom a • totalAugmentation ε x := by
  obtain ⟨a, b, rfl⟩ := hypersurfaceAlgebra_exists_eq f a
  have h : totalAugmentation ε ∘ₗ totalSig sig = 0 :=
    DirectSum.linearMap_ext Q fun j ↦ LinearMap.ext fun u ↦
      (congrArg (totalAugmentation ε) (totalSig_lof sig j u)).trans
        (totalAugmentation_lof_succ ε j _)
  have hy : (hypersurfaceAugmentation f).toAlgebraHom (hypersurfaceVariable f) = 0 :=
    map_zero (Ideal.Quotient.mk (Ideal.span {f}))
  rw [map_add, map_smul, map_smul, map_one, hypersurfaceAction_variable, map_add, map_smul,
    map_smul, map_one, hy, smul_zero, add_zero, smul_assoc, one_smul]
  change totalAugmentation ε (a • x + b • totalSig sig x) = _
  rw [map_add, map_smul, map_smul, ← LinearMap.comp_apply, h, LinearMap.zero_apply, smul_zero,
    add_zero]

/-- The augmentation $\bigoplus_jU_j\to M$ preserves degrees, for $U_j$ in degree `-j` and `M` in
degree zero. -/
theorem totalAugmentation_mem {n : ℤ} {x : ⨁ j, U j} (hx : x ∈ totalGrading (Q := Q) U n) :
    totalAugmentation ε x ∈ zeroGrading Q M n := by
  obtain rfl | ⟨_ | j, u, rfl, rfl⟩ := eq_zero_or_exists_eq_lof U hx
  · rw [map_zero]
    exact zero_mem _
  · exact (zeroGrading_zero Q M).ge trivial
  · rw [totalAugmentation_lof_succ]
    exact zero_mem _

include hε in
/-- If the composite $U_1\to U_0\to M$ is zero, then the augmentation $\bigoplus_jU_j\to M$ vanishes
on the image of the differential. -/
theorem totalAugmentation_totalDel : totalAugmentation ε ∘ₗ totalDel del = 0 :=
  DirectSum.linearMap_ext Q fun j ↦ LinearMap.ext fun u ↦ by
    change totalAugmentation ε (totalDel del (DirectSum.lof Q ℕ U j u)) = 0
    rcases j with _ | _ | j
    · rw [totalDel_lof_zero, map_zero]
    · rw [totalDel_lof_succ, totalAugmentation_lof_zero]
      exact LinearMap.congr_fun hε u
    · rw [totalDel_lof_succ, totalAugmentation_lof_succ]

/-- The augmentation of the differential graded module $U$ over $Q[y\mid\partial(y)=f]$. -/
noncomputable def hypersurfaceModuleHom :
    W ⟶ ofAugmentation (hypersurfaceAugmentation f) M where
  toFun := totalAugmentation ε
  map_smul := totalAugmentation_action sig hss ε
  map_grading _ _ hx := totalAugmentation_mem ε hx
  map_d := totalAugmentation_totalDel del ε hε

variable (hexact : ∀ j, LinearMap.range (del (j + 1)) = LinearMap.ker (del j))
  (hexact₀ : LinearMap.range (del 0) = LinearMap.ker ε) (hsurj : Function.Surjective ε)

include hexact hexact₀ hsurj in
/-- The augmentation $U\to M$ is a quasi-isomorphism if `U` is a resolution of `M`. -/
theorem isQuasiIsomorphism_hypersurfaceModuleHom :
    DifferentialGradedModule.IsQuasiIsomorphism
      (toBaseHom (hypersurfaceModuleHom del sig hdd hss hds0 hds ε hε)) := by
  intro n
  refine ⟨fun m hm _ ↦ ?_, fun x hx hx0 ⟨z, hz, hzx⟩ ↦ ?_⟩
  · replace hm : m ∈ zeroGrading Q M n := hm
    by_cases hn : n = 0
    · subst hn
      obtain ⟨u, rfl⟩ := hsurj m
      refine ⟨moduleIncl del sig hdd hss hds0 hds 0 u, lof_mem_totalGrading rfl u,
        totalDel_lof_zero del u, 0, zero_mem _, ?_⟩
      exact (map_zero _).trans ((congrArg (ε u - ·) (totalAugmentation_lof_zero ε u)).trans
        (sub_self _)).symm
    · obtain rfl : m = 0 := (Submodule.mem_bot Q).1 ((zeroGrading_eq_bot Q M hn).le hm)
      refine ⟨0, zero_mem _, map_zero _, 0, zero_mem _, ?_⟩
      rw [map_zero, map_zero, sub_zero]
  · obtain rfl | ⟨j, u, rfl, rfl⟩ := exists_moduleIncl_eq del sig hdd hss hds0 hds hx
    · exact ⟨0, zero_mem _, map_zero _⟩
    · have hu : ∃ v : U (j + 1), del j v = u := by
        rcases j with _ | j
        · exact hexact₀.ge ((totalAugmentation_lof_zero ε u).symm.trans hzx.symm)
        · refine (hexact j).ge (DirectSum.of_injective (β := U) j ?_)
          exact ((totalDel_lof_succ del j u).symm.trans hx0).trans (map_zero _).symm
      obtain ⟨v, rfl⟩ := hu
      exact ⟨moduleIncl del sig hdd hss hds0 hds (j + 1) v,
        lof_mem_totalGrading (by push_cast; ring) v, totalDel_lof_succ del j v⟩

/-- The identification of $F_0(A,U)$ with $G_0$ commutes with the augmentations. -/
theorem augmentation_shamashEquiv
    (x : resolutionTerm (hypersurfaceAugmentation f) W 0) :
    augmentation (descend (smul_eq_zero_of_module_quotient (f := f) (M := M)) ε)
        (shamashEquiv del sig hdd hss hds0 hds 0 x) =
      resolutionAugmentation (hypersurfaceModuleHom del sig hdd hss hds0 hds ε hε) x.1 := by
  suffices h : x.1 ∈ LinearMap.eqLocus
      ((descend (smul_eq_zero_of_module_quotient (f := f) (M := M)) ε ∘ₗ LinearMap.proj 0 ∘ₗ
        toShamash del sig hdd hss hds0 hds).restrictScalars Q)
      ((resolutionAugmentation (hypersurfaceModuleHom del sig hdd hss hds0 hds ε
        hε)).restrictScalars Q) from h
  refine resolutionTerm_le del sig hdd hss hds0 hds (fun p j u hj ↦ ?_) x.1 x.2
  obtain ⟨rfl, rfl⟩ : p = 0 ∧ j = 0 := by lia
  change descend (smul_eq_zero_of_module_quotient (f := f) (M := M)) ε
    (toShamash del sig hdd hss hds0 hds
      (dividedMk W 0 1 (moduleIncl del sig hdd hss hds0 hds 0 u)) 0) =
    resolutionAugmentation (hypersurfaceModuleHom del sig hdd hss hds0 hds ε hε)
      (dividedMk W 0 1 (moduleIncl del sig hdd hss hds0 hds 0 u))
  rw [toShamash_dividedMk_moduleIncl, Pi.single_eq_same, pow_zero, one_mul, one_smul, descend_mk]
  refine Eq.symm ((resolutionAugmentation_barMk_zero _ _ _).trans ?_)
  exact (one_smul (Q ⧸ Ideal.span {f}) _).trans (totalAugmentation_lof_zero ε u)

variable (hf : IsSMulRegular Q f) [∀ j, Module.Free Q (U j)]

include hdd hss hds0 hds hexact hexact₀ hsurj hf in
/-- **Example 3.1.2** [Avr98]. Let `f` be a regular element of `Q`, $R=Q/(f)$, `M` an `R`-module and
$U\to M$ a resolution by free `Q`-modules with a homotopy `σ` such that
$\partial\sigma+\sigma\partial=f$ and $\sigma^2=0$. Then the complex `G` with the terms
$\bigoplus_iRx^{(i)}\otimes_QU_{n-2i}$ and the differential $\partial(x^{(i)}\otimes
u)=x^{(i-1)}\otimes\sigma(u)+x^{(i)}\otimes\partial(u)$ is a free resolution of `M` over `R`.

Source statement: "Let $R=Q/(f)$ for a non-zero-divisor $f$. If $U$ has a homotopy
$\partial\sigma+\sigma\partial=f\operatorname{id}_U$ with $\sigma^2=0$, then by Remark 2.2.1 it is a
DG module over $A=Q[y\mid\partial(y)=f]$. As $\overline A_1=Ry$ and $\overline A_i=0$ for $i\neq1$,
all but the last summands in the expressions for $\partial'$ and $\partial''$ vanish, so $F(A,U)$
takes the form $\dots\to\bigoplus_iRx^{(i)}\otimes_QU_{n-2i}\xrightarrow{\partial}
\bigoplus_iRx^{(i)}\otimes_QU_{n-1-2i}\to\dots$ where $x^{(i)}=y\otimes\dots\otimes y$ ($i$ copies),
and $\partial(x^{(i)}\otimes u)=x^{(i-1)}\otimes\sigma(u)+x^{(i)}\otimes\partial(u)$."

The identification with $F(A,U)$ is `DifferentialGraded.LeftModule.shamashEquiv`, with
$x^{(i)}=(-1)^iy\otimes\dots\otimes y$. -/
@[paper Avr98 "3.1.2"]
theorem shamash_exact :
    (∀ n, Module.Free (Q ⧸ Ideal.span {f}) (ChainComplex.Shamash.grade (Q ⧸ Ideal.span {f})
      (Reduction f U) n)) ∧
      (∀ n, LinearMap.range (ChainComplex.Shamash.d (fun j ↦ reduceMap f (del j))
          (fun j ↦ reduceMap f (sig j)) (n + 1)) =
        LinearMap.ker (ChainComplex.Shamash.d (fun j ↦ reduceMap f (del j))
          (fun j ↦ reduceMap f (sig j)) n)) ∧
      LinearMap.range (ChainComplex.Shamash.d (fun j ↦ reduceMap f (del j))
          (fun j ↦ reduceMap f (sig j)) 0) =
        LinearMap.ker (augmentation
          (descend (smul_eq_zero_of_module_quotient (f := f) (M := M)) ε)) ∧
      Function.Surjective (augmentation
        (descend (smul_eq_zero_of_module_quotient (f := f) (M := M)) ε)) := by
  have : ∀ n, Module.Free Q ((W).grading n) := instFreeTotalGrading
  have hε : ε ∘ₗ del 0 = 0 := LinearMap.range_le_ker_iff.1 hexact₀.le
  have hU (k : ℤ) (hk : 0 < k) : (W).grading k = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx ↦ by
    obtain rfl | ⟨j, u, hj, -⟩ := eq_zero_or_exists_eq_lof U hx
    · rfl
    · lia
  obtain ⟨h1, h2, h3, h4⟩ := resolution_exact hypersurfaceAlgebra_grading_eq_bot hU
    (isQuasiIsomorphism_hypersurfaceAugmentation hf) _
    (isQuasiIsomorphism_hypersurfaceModuleHom del sig hdd hss hds0 hds ε hε hexact hexact₀ hsurj)
  let e := shamashEquiv del sig hdd hss hds0 hds
  exact ⟨fun n ↦ Module.Free.of_equiv (e n), exact_of_linearEquiv e
    (shamashEquiv_resolutionD del sig hdd hss hds0 hds)
    (augmentation_shamashEquiv del sig hdd hss hds0 hds ε hε) h2 h3 h4⟩

end Shamash

end DifferentialGraded.LeftModule
