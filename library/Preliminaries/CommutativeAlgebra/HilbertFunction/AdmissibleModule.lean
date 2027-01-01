/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HilbertFunction/AdmissibleModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.CommutativeAlgebra.DirectSum.GradedSubmodule

/-!
# Numerical polynomials and graded modules over a polynomial ring

## Main definitions

* `IsNumericalPolynomial`: a function `ℕ → ℤ` is eventually an integer combination of
  binomial coefficients.
* `AdmissibleGradedModule`: a finitely generated graded module over `k[X_1, …, X_d]`.

## Main results

* `isNumericalPolynomial_of_difference`: a function is a numerical polynomial if its first
  difference is one.
-/

@[expose] public section

universe u

namespace DCAG.HilbertFunction.PolynomialQuotient

variable {k : Type*} [Field k] {d : ℕ}

/-! ### Numerical polynomials -/

/-- `f : ℕ → ℤ` is a numerical polynomial in the `ℕ`-indexed sense if it is eventually equal to a
finite integer combination of binomial coefficients `n ↦ ∑ i, (n.choose i) • a i`. -/
def IsNumericalPolynomial (f : ℕ → ℤ) : Prop :=
  ∃ (r : ℕ) (a : Fin (r + 1) → ℤ),
    ∀ᶠ n in Filter.atTop, f n = ∑ i : Fin (r + 1), (n.choose (i : ℕ)) • a i

/-- If `f = g` eventually and `g` is a `ℕ`-indexed numerical polynomial, so is `f`. -/
theorem IsNumericalPolynomial.congr {f g : ℕ → ℤ}
    (h : ∀ᶠ n in Filter.atTop, f n = g n)
    (hg : IsNumericalPolynomial g) : IsNumericalPolynomial f := by
  obtain ⟨r, a, ha⟩ := hg
  exact ⟨r, a, h.and ha |>.mono (fun n ⟨h1, h2⟩ ↦ h1.trans h2)⟩

/-- A function `f` is a numerical polynomial if and only if it is eventually
`∑ i ∈ range (t + 1), n.choose i • c i` for some `t` and `c : ℕ → ℤ`. -/
theorem isNumericalPolynomial_iff_range (f : ℕ → ℤ) :
    IsNumericalPolynomial f ↔
      ∃ (t : ℕ) (c : ℕ → ℤ),
        ∀ᶠ n in Filter.atTop, f n = ∑ i ∈ Finset.range (t + 1), n.choose i • c i := by
  constructor
  · rintro ⟨r, a, ha⟩
    refine ⟨r, fun i ↦ if h : i < r + 1 then a ⟨i, h⟩ else 0, ha.mono (fun n hn ↦ ?_)⟩
    rw [hn, Finset.sum_range fun i ↦ n.choose i • (if h : i < r + 1 then a ⟨i, h⟩ else (0 : ℤ))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  · rintro ⟨t, c, hc⟩
    refine ⟨t, fun i ↦ c (i : ℕ), hc.mono (fun n hn ↦ ?_)⟩
    rw [hn, Finset.sum_range fun i ↦ n.choose i • c i]

/-- A numerical polynomial has coefficient families of every length from some length on. -/
theorem IsNumericalPolynomial.exists_forall_ge {f : ℕ → ℤ}
    (hf : IsNumericalPolynomial f) :
    ∃ t, ∀ T ≥ t, ∃ c : ℕ → ℤ,
      ∀ᶠ n in Filter.atTop, f n = ∑ i ∈ Finset.range (T + 1), (n.choose i : ℤ) * c i := by
  obtain ⟨t, c, hc⟩ := (isNumericalPolynomial_iff_range f).mp hf
  refine ⟨t, fun T hT ↦ ⟨fun i ↦ if i < t + 1 then c i else 0, hc.mono fun n hn ↦ ?_⟩⟩
  rw [hn, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hT))
    fun i _ hi ↦ by simp [Finset.mem_range.not.mp hi]]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]

/-- Additive closure. -/
theorem IsNumericalPolynomial.add {f g : ℕ → ℤ}
    (hf : IsNumericalPolynomial f) (hg : IsNumericalPolynomial g) :
    IsNumericalPolynomial (fun n ↦ f n + g n) := by
  obtain ⟨t, ht⟩ := hf.exists_forall_ge
  obtain ⟨s, hs⟩ := hg.exists_forall_ge
  obtain ⟨c, hc⟩ := ht _ (le_max_left t s)
  obtain ⟨e, he⟩ := hs _ (le_max_right t s)
  refine (isNumericalPolynomial_iff_range _).mpr ⟨max t s, c + e, ?_⟩
  filter_upwards [hc, he] with n hcn hen
  simp [hcn, hen, ← Finset.sum_add_distrib, mul_add]

/-- Negation closure. -/
theorem IsNumericalPolynomial.neg {f : ℕ → ℤ}
    (hf : IsNumericalPolynomial f) :
    IsNumericalPolynomial (fun n ↦ -f n) := by
  rw [isNumericalPolynomial_iff_range] at hf ⊢
  obtain ⟨t, c, hc⟩ := hf
  refine ⟨t, fun i ↦ -c i, hc.mono (fun n hn ↦ ?_)⟩
  rw [hn]
  simp only [smul_neg]
  exact (Finset.sum_neg_distrib _).symm

/-- The difference of two numerical polynomials is a numerical polynomial. -/
theorem IsNumericalPolynomial.sub {f g : ℕ → ℤ}
    (hf : IsNumericalPolynomial f) (hg : IsNumericalPolynomial g) :
    IsNumericalPolynomial (fun n ↦ f n - g n) :=
  (hf.add hg.neg).congr (Filter.Eventually.of_forall fun n ↦ by ring)

/-- An integral combination of binomial coefficients is a numerical polynomial. -/
theorem isNumericalPolynomial_binomial_sum (t : ℕ) (c : ℕ → ℤ) :
    IsNumericalPolynomial
      (fun n ↦ ∑ i ∈ Finset.range (t + 1), n.choose i • c i) := by
  rw [isNumericalPolynomial_iff_range]
  exact ⟨t, c, Filter.Eventually.of_forall (fun _ ↦ rfl)⟩

/-- A constant function is a `ℕ`-indexed numerical polynomial. -/
theorem IsNumericalPolynomial.const (K : ℤ) : IsNumericalPolynomial fun _ ↦ K :=
  (isNumericalPolynomial_binomial_sum 0 fun _ ↦ K).congr (.of_forall fun n ↦ by simp)

/-- A single binomial coefficient `n ↦ n.choose i` is a `ℕ`-indexed numerical polynomial. -/
private theorem IsNumericalPolynomial.choose (i : ℕ) :
    IsNumericalPolynomial fun n ↦ (n.choose i : ℤ) :=
  (isNumericalPolynomial_binomial_sum i (Pi.single i 1)).congr
    (.of_forall fun n ↦ by simp [Pi.single_apply])

/-- An integer multiple of a `ℕ`-indexed numerical polynomial is one. -/
private theorem IsNumericalPolynomial.const_mul (m : ℤ) {f : ℕ → ℤ}
    (hf : IsNumericalPolynomial f) : IsNumericalPolynomial fun n ↦ m * f n := by
  rw [isNumericalPolynomial_iff_range] at hf ⊢
  obtain ⟨t, c, hc⟩ := hf
  refine ⟨t, fun i ↦ m * c i, hc.mono fun n hn ↦ ?_⟩
  rw [hn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (mul_smul_comm _ _ _)

/-- A shifted binomial coefficient `n ↦ (n - 1).choose i` is a `ℕ`-indexed numerical polynomial. -/
private theorem IsNumericalPolynomial.choose_sub_one (i : ℕ) :
    IsNumericalPolynomial fun n ↦ ((n - 1).choose i : ℤ) := by
  induction i with
  | zero => simpa using const 1
  | succ i ih =>
    refine ((choose (i + 1)).sub ih).congr (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.add_sub_cancel, Nat.choose_succ_succ]
    push_cast
    ring

/-- A finite sum of `ℕ`-indexed numerical polynomials is one. -/
private theorem IsNumericalPolynomial.sum_range (N : ℕ) {F : ℕ → ℕ → ℤ}
    (hF : ∀ i, IsNumericalPolynomial (F i)) :
    IsNumericalPolynomial fun n ↦ ∑ i ∈ Finset.range N, F i n := by
  induction N with
  | zero => simpa using const 0
  | succ N ih => simpa only [Finset.sum_range_succ] using ih.add (hF N)

/-- The unit shift `n ↦ g (n - 1)` of an `ℕ`-indexed numerical polynomial is again one. -/
theorem IsNumericalPolynomial.comp_sub_one {g : ℕ → ℤ}
    (hg : IsNumericalPolynomial g) :
    IsNumericalPolynomial (fun n ↦ g (n - 1)) := by
  obtain ⟨t, c, hc⟩ := (isNumericalPolynomial_iff_range g).mp hg
  refine (sum_range (t + 1) fun i ↦ (choose_sub_one i).const_mul (c i)).congr ?_
  filter_upwards [(Filter.tendsto_sub_atTop_nat 1).eventually hc] with n hn
  simp [hn, mul_comm]

/-- If the first difference `n ↦ f n - f (n-1)` of `f : ℕ → ℤ` is a `ℕ`-indexed numerical
polynomial, then so is `f`. -/
@[stacks 00JZ "values in `ℤ`"]
theorem isNumericalPolynomial_of_difference (f : ℕ → ℤ)
    (h : IsNumericalPolynomial (fun n ↦ f n - f (n - 1))) :
    IsNumericalPolynomial f := by
  obtain ⟨t, c, hc⟩ := (isNumericalPolynomial_iff_range _).mp h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hc
  -- a function whose first difference is that of `f`
  let F (n : ℕ) : ℤ := ∑ i ∈ Finset.range (t + 1), c i * ((n + 1).choose (i + 1) : ℤ)
  have hF : IsNumericalPolynomial F := .sum_range _ fun i ↦
    .const_mul (c i) (((IsNumericalPolynomial.choose i).add (.choose (i + 1))).congr
      (.of_forall fun n ↦ by rw [Nat.choose_succ_succ]; push_cast; rfl))
  have hconst (n) (hn : N ≤ n) : f n = F n + (f N - F N) := by
    induction n, hn using Nat.le_induction with
    | base => ring
    | succ n hn ih =>
      have hd : F (n + 1) - F n = ∑ i ∈ Finset.range (t + 1), (n + 1).choose i • c i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Nat.choose_succ_succ (n + 1) i, nsmul_eq_mul]
        push_cast
        ring
      have := hN (n + 1) (by lia)
      rw [← hd, Nat.add_sub_cancel] at this
      linarith
  exact (hF.add (.const (f N - F N))).congr (Filter.eventually_atTop.mpr ⟨N, hconst⟩)

/-! ### Hilbert functions of graded modules -/

/-- A finitely generated graded module over `k[X_1, …, X_d]` with parts `Mgr n`, `n : ℕ`, that are
finite-dimensional over `k`. It lies in the universe of `k`. -/
structure AdmissibleGradedModule (k : Type u) [Field k] (d : ℕ) where
  /-- the underlying module -/
  M : Type u
  [addCommGroup : AddCommGroup M]
  [moduleK : Module k M]
  [moduleS : Module (MvPolynomial (Fin d) k) M]
  [tower : IsScalarTower k (MvPolynomial (Fin d) k) M]
  /-- the `ℕ`-grading by `k`-submodules -/
  Mgr : ℕ → Submodule k M
  /-- the grading is internally independent (direct) -/
  iSupIndep : iSupIndep Mgr
  /-- the grading spans `M` -/
  iSup_eq : iSup Mgr = ⊤
  /-- each graded piece is finite-dimensional over `k` -/
  finite : ∀ n, Module.Finite k (Mgr n)
  /-- multiplication by a variable sends `M_n` into `M_{n+1}` -/
  smul_mem :
    ∀ (i : Fin d) (n : ℕ) (x : M),
      x ∈ Mgr n → ((MvPolynomial.X i : MvPolynomial (Fin d) k) • x) ∈ Mgr (n + 1)
  /-- `M` is finitely generated as an `S`-module -/
  fg : Module.Finite (MvPolynomial (Fin d) k) M

attribute [instance] AdmissibleGradedModule.addCommGroup AdmissibleGradedModule.moduleK
  AdmissibleGradedModule.moduleS AdmissibleGradedModule.tower

/-- The generalized Hilbert function of an admissible graded module: `H_M(n) = dim_k(M_n)`, as a
`ℤ`-valued function. -/
noncomputable def AdmissibleGradedModule.hilb {d : ℕ} (A : AdmissibleGradedModule k d) (n : ℕ) :
    ℤ :=
  (Module.finrank k (A.Mgr n) : ℤ)

/-- An admissible graded module over `S^{(0)} = k` is finite-dimensional, hence supported in
finitely many degrees, so its Hilbert function is eventually `0`. -/
theorem AdmissibleGradedModule.hilb_eventually_eq_zero (A : AdmissibleGradedModule k 0) :
    ∀ᶠ n in Filter.atTop, A.hilb n = 0 := by
  -- `MvPolynomial (Fin 0) k` is finite over `k`, so via the scalar tower and `A.fg`,
  -- `A.M` is finite-dimensional over `k`.
  have hSfin : Module.Finite k (MvPolynomial (Fin 0) k) :=
    Module.Finite.of_surjective (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.toLinearMap
      (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.surjective
  have hfgS : Module.Finite (MvPolynomial (Fin 0) k) A.M := A.fg
  have hMfin : Module.Finite k A.M := Module.Finite.trans (MvPolynomial (Fin 0) k) A.M
  -- The independent family `A.Mgr` has finite non-⊥ support.
  have hfin : {n | A.Mgr n ≠ ⊥}.Finite := WellFoundedLT.finite_ne_bot_of_iSupIndep A.iSupIndep
  -- Bound the support.
  obtain ⟨N, hN⟩ := hfin.bddAbove
  rw [Filter.eventually_atTop]
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hbot : A.Mgr n = ⊥ := by
    by_contra h
    have : n ≤ N := hN h
    lia
  change (Module.finrank k (A.Mgr n) : ℤ) = 0
  rw [hbot]
  simp [finrank_bot]

/-- The decomposition of a graded module into its parts. -/
@[instance_reducible]
noncomputable def AdmissibleGradedModule.decomposition (A : AdmissibleGradedModule k d) :
    DirectSum.Decomposition A.Mgr :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top A.iSupIndep
    A.iSup_eq).chooseDecomposition

/-- Multiplication by the last variable. -/
noncomputable def mulXLast (A : AdmissibleGradedModule k (d + 1)) : A.M →ₗ[k] A.M :=
  Algebra.lsmul k k A.M (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k)

/-- Multiplication by the last variable raises degrees by one. -/
theorem mulXLast_mem (A : AdmissibleGradedModule k (d + 1)) (m : ℕ) (x : A.M) (hx : x ∈ A.Mgr m) :
    mulXLast A x ∈ A.Mgr (m + 1) :=
  A.smul_mem (Fin.last d) m x hx

/-- Multiplication by the last variable, as a `k`-linear map from the part of degree `m` to that of
degree `m + 1`. -/
noncomputable def mulXLastDeg (A : AdmissibleGradedModule k (d + 1)) (m : ℕ) :
    A.Mgr m →ₗ[k] A.Mgr (m + 1) :=
  (mulXLast A).restrict (mulXLast_mem A m)

/-! ### Modules killed by the last variable -/

/-- The `k`-algebra map `S^{(d+1)} → S^{(d)}` sending the last variable to `0` and the
remaining variables to themselves. -/
noncomputable def qmap (k : Type*) [Field k] (d : ℕ) :
    MvPolynomial (Fin (d + 1)) k →ₐ[k] MvPolynomial (Fin d) k :=
  MvPolynomial.aeval (Fin.lastCases (0 : MvPolynomial (Fin d) k) MvPolynomial.X)

/-- Setting the last variable to zero is a left inverse of adjoining it: `qmap` undoes
`rename Fin.castSucc`. -/
theorem qmap_rename_castSucc (k : Type*) [Field k] (d : ℕ) (p : MvPolynomial (Fin d) k) :
    qmap k d (MvPolynomial.rename Fin.castSucc p) = p := by
  have : (Fin.lastCases (0 : MvPolynomial (Fin d) k) MvPolynomial.X) ∘ Fin.castSucc =
      MvPolynomial.X := funext fun i ↦ by simp
  rw [qmap, MvPolynomial.aeval_rename, this, MvPolynomial.aeval_X_left_apply]

/-- The map setting the last variable to zero is surjective. -/
theorem qmap_surjective (k : Type*) [Field k] (d : ℕ) : Function.Surjective (qmap k d) := fun p ↦
  ⟨MvPolynomial.rename Fin.castSucc p, qmap_rename_castSucc k d p⟩

/-- The difference `s - rename(castSucc)(qmap s)` lies in the ideal generated by the last
variable; hence it annihilates anything killed by the last variable. -/
theorem sub_rename_qmap_mem_span_X_last (k : Type*) [Field k] (d : ℕ)
    (s : MvPolynomial (Fin (d + 1)) k) :
    s - (MvPolynomial.rename Fin.castSucc) (qmap k d s) ∈
      Ideal.span {(MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k)} := by
  rw [← Ideal.Quotient.eq]
  let I : Ideal (MvPolynomial (Fin (d + 1)) k) := Ideal.span {MvPolynomial.X (Fin.last d)}
  have : Ideal.Quotient.mkₐ k I =
      (Ideal.Quotient.mkₐ k I).comp ((MvPolynomial.rename Fin.castSucc).comp (qmap k d)) := by
    ext j
    induction j using Fin.lastCases with
    | last => simp [qmap, I]
    | cast j => simp [qmap]
  exact DFunLike.congr_fun this s

/-- A graded module over `k[X_1, …, X_{d+1}]` that the last variable kills is a graded module over
`k[X_1, …, X_d]`. -/
theorem exists_admissible_of_X_last_smul_eq_zero {k : Type u} [Field k] {N : Type u}
    [AddCommGroup N] [Module k N] [Module (MvPolynomial (Fin (d + 1)) k) N]
    [IsScalarTower k (MvPolynomial (Fin (d + 1)) k) N]
    [hN : Module.Finite (MvPolynomial (Fin (d + 1)) k) N]
    (h₀ : ∀ x : N, (MvPolynomial.X (Fin.last d) : MvPolynomial (Fin (d + 1)) k) • x = 0)
    (𝒩 : ℕ → Submodule k N) (hind : iSupIndep 𝒩) (hsup : iSup 𝒩 = ⊤)
    (hfin : ∀ n, Module.Finite k (𝒩 n)) (hX : ∀ (i : Fin (d + 1)) (n : ℕ), ∀ x ∈ 𝒩 n,
      (MvPolynomial.X i : MvPolynomial (Fin (d + 1)) k) • x ∈ 𝒩 (n + 1)) :
    ∃ B : AdmissibleGradedModule k d, ∀ n, B.hilb n = Module.finrank k (𝒩 n) := by
  let ren : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin (d + 1)) k :=
    MvPolynomial.rename Fin.castSucc
  let _ : Module (MvPolynomial (Fin d) k) N := Module.compHom N ren.toRingHom
  have hren (p : MvPolynomial (Fin d) k) (x : N) : p • x = ren p • x := rfl
  have hq (s : MvPolynomial (Fin (d + 1)) k) (x : N) : s • x = qmap k d s • x := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (sub_rename_qmap_mem_span_X_last k d s)
    rw [hren, ← sub_eq_zero, ← sub_smul, ht, mul_comm, mul_smul, h₀, smul_zero]
  have : IsScalarTower k (MvPolynomial (Fin d) k) N :=
    ⟨fun c p x ↦ by rw [hren, hren, map_smul, smul_assoc]⟩
  have : RingHomSurjective (qmap k d).toRingHom := ⟨qmap_surjective k d⟩
  let f : N →ₛₗ[(qmap k d).toRingHom] N := { AddMonoidHom.id N with map_smul' := hq }
  exact ⟨{ M := N, Mgr := 𝒩, iSupIndep := hind, iSup_eq := hsup, finite := hfin
           smul_mem i n x hx := by
            rw [hren, MvPolynomial.rename_X]
            exact hX i.castSucc n x hx
           fg := Module.Finite.of_surjective f fun x ↦ ⟨x, rfl⟩ }, fun _ ↦ rfl⟩

/-- The kernel of multiplication by the last variable on an admissible graded module over
`d + 1` variables is again admissible, over `d` variables, with the expected dimensions. -/
theorem exists_kernel_admissible {d : ℕ} (A : AdmissibleGradedModule k (d + 1)) :
    ∃ Kmod : AdmissibleGradedModule k d,
      ∀ m : ℕ, Kmod.hilb m = (Module.finrank k (LinearMap.ker (mulXLastDeg A m)) : ℤ) := by
  let _ := A.decomposition
  let K := Submodule.torsionBy (MvPolynomial (Fin (d + 1)) k) A.M (MvPolynomial.X (Fin.last d))
  let φ : K →ₗ[k] A.M := K.subtype.restrictScalars k
  have hφ : Function.Injective φ := K.injective_subtype
  have hrange : LinearMap.range φ = LinearMap.ker (mulXLast A) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have := A.fg
  have := isNoetherian_of_isNoetherianRing_of_finite (MvPolynomial (Fin (d + 1)) k) A.M
  have : ∀ n, Module.Finite k (A.Mgr n) := A.finite
  obtain ⟨B, hB⟩ := exists_admissible_of_X_last_smul_eq_zero (N := K)
    (fun x ↦ Submodule.smul_torsionBy _ x) (fun n ↦ (A.Mgr n).comap φ)
    (Submodule.iSupIndep_comap_of_injective φ hφ A.iSupIndep)
    (Submodule.iSup_comap_eq_top_of_isHomogeneous_range φ hφ (hrange ▸
      DirectSum.isHomogeneous_ker A.Mgr A.Mgr (mulXLast A) (mulXLast_mem A)
        (add_left_injective 1)))
    (fun n ↦ Module.Finite.of_injective (φ.restrict fun x hx ↦ hx)
      fun x y h ↦ Subtype.ext (hφ (congrArg (A.Mgr n).subtype h :)))
    (fun i n x hx ↦ A.smul_mem i n x hx)
  refine ⟨B, fun m ↦ ?_⟩
  have hker : (LinearMap.ker (mulXLastDeg A m)).map (A.Mgr m).subtype =
      LinearMap.ker (mulXLast A) ⊓ A.Mgr m := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨Subtype.ext_iff.mp hy, y.2⟩,
      fun ⟨hx, hx'⟩ ↦ ⟨⟨x, hx'⟩, Subtype.ext hx, rfl⟩⟩
  rw [hB, (Submodule.equivMapOfInjective φ hφ _).finrank_eq, Submodule.map_comap_eq, hrange,
    ← hker, Submodule.finrank_map_subtype_eq]

end DCAG.HilbertFunction.PolynomialQuotient
