/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AcyclicClosureMinimal
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.CoefficientChange
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.CoefficientChangeTensor
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.StageHomologyFinite
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Tor

/-!
# Tor and the stages of an acyclic closure

Let $R'\to R$ be a surjection of rings, `R` local with residue field `k`.  Let $F'$ be a Tate
resolution of `k` over $R'$ and `X` an acyclic closure of `k` over `R` whose variables contain those
of $F'$, with the same boundaries.  Then $F'\otimes_{R'}R$ is the stage of `X` on these variables,
so its homology is $\operatorname{Tor}^{R'}(R,k)$.  If `X` has finitely many variables, then
$\operatorname{Tor}^{R'}_p(R,k)=0$ for all large `p`.

## Main results

* `…Resolution.exists_isCoefficientChange_of_indices`: the comparison of $F'$ and `X` when $F'$ has
  variables of degrees one and two only.
* `…Resolution.torIsoHomologyBaseChange`: $H(F'\otimes_{R'}R)=\operatorname{Tor}^{R'}(R,k)$.
* `…Resolution.isZero_tor_of_exact_stage`: exactness of the stage of `X` in a positive degree gives
  the vanishing of Tor in this degree.
* `…Resolution.exists_forall_isZero_tor_of_finite`: the vanishing for large `p`.

## References

* [Gul71] T. H. Gulliksen, *A homological characterization of local complete intersections*.

## Tags

Tate resolution, Tor, acyclic closure
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing TensorProduct

namespace DividedPowers.TateResolution.Resolution

attribute [local instance] Resolution.ring Resolution.algebra Resolution.graded Resolution.strict
  Resolution.dga Resolution.compatible

variable {R' R S : Type u} [CommRing R'] [CommRing R] [CommRing S] [Algebra R' R] [Algebra R' S]
  [Algebra R S] {φ' : MvPolynomial PEmpty.{u + 1} R' →ₐ[R'] S}
  {φ : MvPolynomial PEmpty.{u + 1} R →ₐ[R] S} {T' : Resolution R' S PEmpty.{u + 1} φ'}
  {T : Resolution R S PEmpty.{u + 1} φ} {e : T'.polynomial.Variable ↪ T.polynomial.Variable}
  {θ : T'.A →+* T.A}

private theorem coefficientChange_map_algebraMap
    (hθ : T'.polynomial.IsCoefficientChange T.polynomial (MvPolynomial.map (algebraMap R' R)) e θ)
    (r : R') : θ (algebraMap R' T'.A r) = algebraMap R T.A (algebraMap R' R r) := by
  rw [← T'.coefficient.commutes r, hθ.map_coefficient, MvPolynomial.algebraMap_eq,
    MvPolynomial.map_C]
  exact T.coefficient.commutes _

/-- Let $F'$ and `X` be Tate resolutions of `S` over $R'$ and over an $R'$-algebra `R`.  Suppose
that $F'$ has the variables $x_1,\dots,x_m$ of degree one and $y_1,\dots,y_c$ of degree two and no
others, with $\partial x_i=s_i$ and $\partial y_j=\sum_ia_{ij}x_i$, and that `X` has these variables
of degree one and distinct variables of degree two with the same boundaries.  Then the change of
coefficients from $F'$ to `X` commutes with the differentials on the variables, and its image
contains the variables of `X` of degree one. -/
theorem exists_isCoefficientChange_of_indices {R' R S : Type u} [CommRing R'] [CommRing R]
    [CommRing S] [Algebra R' R] [Algebra R' S] [Algebra R S]
    {φ' : MvPolynomial PEmpty.{u + 1} R' →ₐ[R'] S} {φ : MvPolynomial PEmpty.{u + 1} R →ₐ[R] S}
    (T' : Resolution R' S PEmpty.{u + 1} φ') (T : Resolution R S PEmpty.{u + 1} φ) {m c : ℕ}
    (hT' : ∀ n, 2 ≤ n → IsEmpty (T'.polynomialIndices n))
    (e₀' : Fin m ≃ T'.polynomialIndices 0) (e₁' : Fin c ≃ T'.polynomialIndices 1)
    (e₀ : Fin m ≃ T.polynomialIndices 0) (e₁ : Fin c ↪ T.polynomialIndices 1)
    (s : Fin m → R') (a : Fin m → Fin c → R')
    (h₀' : ∀ i, T'.differential (T'.generator 0 (e₀' i)) = algebraMap R' T'.A (s i))
    (h₁' : ∀ j, T'.differential (T'.generator 1 (e₁' j)) = ∑ i, a i j • T'.generator 0 (e₀' i))
    (h₀ : ∀ i, T.differential (T.generator 0 (e₀ i)) = algebraMap R T.A (algebraMap R' R (s i)))
    (h₁ : ∀ j, T.differential (T.generator 1 (e₁ j)) =
      ∑ i, algebraMap R' R (a i j) • T.generator 0 (e₀ i)) :
    ∃ (e : T'.polynomial.Variable ↪ T.polynomial.Variable) (θ : T'.A →+* T.A),
      T'.polynomial.IsCoefficientChange T.polynomial (MvPolynomial.map (algebraMap R' R)) e θ ∧
      (∀ j, θ (T'.differential (T'.polynomial.generator j)) =
        T.differential (T.polynomial.generator (e j))) ∧
      ∀ i, T.polynomial.varDegree i = 1 → i ∈ Set.range e := by
  let ε : ∀ n, T'.polynomialIndices n ↪ T.polynomialIndices n
    | 0 => (e₀'.symm.trans e₀).toEmbedding
    | 1 => e₁'.symm.toEmbedding.trans e₁
    | n + 2 => ⟨fun i ↦ ((hT' (n + 2) (Nat.le_add_left 2 n)).false i).elim,
        fun i ↦ ((hT' (n + 2) (Nat.le_add_left 2 n)).false i).elim⟩
  let e : T'.polynomial.Variable ↪ T.polynomial.Variable :=
    (Function.Embedding.refl ℕ).sigmaMap ε
  obtain ⟨θ, hθ⟩ := T'.polynomial.exists_isCoefficientChange T.polynomial (algebraMap R' R)
    (MvPolynomial.map (algebraMap R' R)) (fun r ↦ MvPolynomial.map_C _ r) e fun _ ↦ rfl
  have hθr (r : R') : θ (algebraMap R' T'.A r) = algebraMap R T.A (algebraMap R' R r) :=
    coefficientChange_map_algebraMap hθ r
  have hgen₀ (i : Fin m) : θ (T'.generator 0 (e₀' i)) = T.generator 0 (e₀ i) :=
    (hθ.map_generator ⟨0, e₀' i⟩).trans
      (congrArg (fun k ↦ T.generator 0 (e₀ k)) (e₀'.symm_apply_apply i))
  refine ⟨e, θ, hθ, ?_, ?_⟩
  · rintro ⟨_ | _ | n, j⟩
    · obtain ⟨i, rfl⟩ := e₀'.surjective j
      refine ((congrArg θ (h₀' i)).trans ((hθr _).trans (h₀ i).symm)).trans ?_
      exact congrArg (fun k ↦ T.differential (T.generator 0 (e₀ k))) (e₀'.symm_apply_apply i).symm
    · obtain ⟨j, rfl⟩ := e₁'.surjective j
      have : θ (∑ i, a i j • T'.generator 0 (e₀' i)) =
          ∑ i, algebraMap R' R (a i j) • T.generator 0 (e₀ i) := by
        simp only [map_sum, Algebra.smul_def, map_mul, hθr, hgen₀]
      refine ((congrArg θ (h₁' j)).trans (this.trans (h₁ j).symm)).trans ?_
      exact congrArg (fun k ↦ T.differential (T.generator 1 (e₁ k))) (e₁'.symm_apply_apply j).symm
    · exact ((hT' (n + 2) (Nat.le_add_left 2 n)).false j).elim
  · rintro ⟨n, i⟩ (hn : n + 1 = 1)
    obtain rfl : n = 0 := Nat.succ_injective hn
    refine ⟨⟨0, e₀' (e₀.symm i)⟩, Sigma.ext rfl (heq_of_eq ?_)⟩
    exact (congrArg e₀ (e₀'.symm_apply_apply _)).trans (e₀.apply_symm_apply i)

/-- The tensor product of the inclusion of a homogeneous piece of a graded module is injective, the
piece being a direct summand. -/
theorem lTensor_subtype_grade_injective {A : Type u} [AddCommGroup A] [Module R' A]
    (𝒜 : ℕ → Submodule R' A) [DirectSum.Decomposition 𝒜] (R : Type u) [CommRing R] [Algebra R' R]
    (n : ℕ) : Function.Injective (LinearMap.lTensor R (𝒜 n).subtype) := by
  let p : A →ₗ[R'] 𝒜 n := DirectSum.component R' ℕ (fun i ↦ 𝒜 i) n ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
  have hp : p ∘ₗ (𝒜 n).subtype = LinearMap.id := by
    ext x
    exact DirectSum.decompose_of_mem_same 𝒜 x.2
  refine Function.LeftInverse.injective (g := LinearMap.lTensor R p) fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hp, LinearMap.lTensor_id,
    LinearMap.id_apply]

/-- The complex $R\otimes_{R'}F'$, for a Tate resolution $F'$ of `S` over $R'$: the complex
underlying the base change $F=F'\otimes_{R'}R$ of the differential graded algebra $F'$. -/
noncomputable def baseChangeComplex (T' : Resolution R' S PEmpty.{u + 1} φ')
    (hφ' : Function.Surjective φ') (R : Type u) [CommRing R] [Algebra R' R] :
    ChainComplex (ModuleCat.{u} R') ℕ :=
  (((MonoidalCategory.tensoringLeft (ModuleCat.{u} R')).obj
    (ModuleCat.of R' R)).mapHomologicalComplex _).obj (T'.projectiveResolution hφ').complex

/-- **$H(F)=\operatorname{Tor}^{R'}(R,S)$** for $F=F'\otimes_{R'}R$, where $F'$ is a Tate resolution
of `S` over $R'$, since $F'$ is a projective resolution of `S`.

In the proof of the theorem of [Gul71]: "But $H(F)=\operatorname{Tor}^{R'}(k,R)$". -/
noncomputable def torIsoHomologyBaseChange (T' : Resolution R' S PEmpty.{u + 1} φ')
    (hφ' : Function.Surjective φ') (R : Type u) [CommRing R] [Algebra R' R] (n : ℕ) :
    ((Tor (ModuleCat.{u} R') n).obj (ModuleCat.of R' R)).obj (ModuleCat.of R' S) ≅
      (T'.baseChangeComplex hφ' R).homology n :=
  (T'.projectiveResolution hφ').isoLeftDerivedObj
    ((MonoidalCategory.tensoringLeft (ModuleCat.{u} R')).obj (ModuleCat.of R' R)) n

/-- Let $R'\to R$ be a surjection and let the variables of a Tate resolution $F'$ over $R'$ be among
those of a Tate resolution `X` over `R`.  The homomorphism $F'\otimes_{R'}R\to X$ is injective. -/
theorem injective_baseChangeHom_map (hR : Function.Surjective (algebraMap R' R))
    (hθ : T'.polynomial.IsCoefficientChange T.polynomial
      (MvPolynomial.map (algebraMap R' R)) e θ) :
    Function.Injective (hθ.baseChangeHom fun r ↦ MvPolynomial.map_C _ r) := by
  refine hθ.baseChangeHom_injective _ hR fun p hp ↦ ?_
  obtain ⟨r, rfl⟩ := MvPolynomial.C_surjective PEmpty.{u + 1} p
  rw [MvPolynomial.map_C] at hp
  exact ⟨r, MvPolynomial.C_injective _ _ (by rw [hp, map_zero]), rfl⟩

/-- Let $R'\to R$ be a surjection, let $F'$ and `X` be Tate resolutions of `S` over $R'$ and over
`R`, and let the variables of $F'$ be among those of `X`, with the same boundaries.  Then
$F=F'\otimes_{R'}R$ is the stage of `X` on the variables of $F'$: if every cycle of degree `n + 1`
of the stage is a boundary of the stage, then $H_{n+1}(F)=0$. -/
theorem exactAt_baseChangeComplex_of_exact_stage (hφ' : Function.Surjective φ')
    (hR : Function.Surjective (algebraMap R' R))
    (hθ : T'.polynomial.IsCoefficientChange T.polynomial
      (MvPolynomial.map (algebraMap R' R)) e θ)
    (hd : ∀ j, θ (T'.differential (T'.polynomial.generator j)) =
      T.differential (T.polynomial.generator (e j)))
    (V : Finset T.polynomial.Variable) (hV : ∀ i, i ∈ V ↔ i ∈ Set.range e) (n : ℕ)
    (hex : ∀ a ∈ T.polynomial.stageGrade V (n + 1), T.differential a = 0 →
      ∃ b ∈ T.polynomial.stageGrade V (n + 2), T.differential b = a) :
    (T'.baseChangeComplex hφ' R).ExactAt (n + 1) := by
  have hθd := hθ.map_d T'.differential T.differential hd
  have h0 (m : ℕ) (x : T'.grade m) (hx : θ x = 0) : (1 : R) ⊗ₜ[R'] x = 0 := by
    refine lTensor_subtype_grade_injective T'.grade R m ?_
    refine injective_baseChangeHom_map hR hθ ?_
    rw [LinearMap.lTensor_tmul, map_zero, map_zero]
    exact (hθ.baseChangeHom_tmul _ 1 (x : T'.A)).trans (by rw [hx, smul_zero])
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro (y : R ⊗[R'] T'.grade (n + 1)) hy
  obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective R' (T'.grade (n + 1)) R hR y
  have hcd (m : ℕ) (z : T'.grade (m + 1)) :
      (T'.projectiveResolution hφ').complex.d (m + 1) m z = T'.differentialAt m z :=
    congrArg (fun f ↦ f.hom z) (T'.complex_d m)
  have hdx : (1 : R) ⊗ₜ[R'] T'.differentialAt n x = 0 := by rw [← hcd]; exact hy
  have hdx' : T.differential (θ x) = 0 := by
    have h := congrArg (hθ.baseChangeHom (fun r ↦ MvPolynomial.map_C _ r) ∘
      LinearMap.lTensor R (T'.grade n).subtype) hdx
    rw [Function.comp_apply, Function.comp_apply, LinearMap.lTensor_tmul, map_zero, map_zero] at h
    rw [← hθd]
    exact (one_smul R _).symm.trans ((hθ.baseChangeHom_tmul _ 1 _).symm.trans h)
  obtain ⟨b, hb, hbx⟩ := hex (θ x)
    ⟨hθ.map_mem x.2, hθ.map_mem_stage (fun j ↦ (hV _).2 ⟨j, rfl⟩) x⟩ hdx'
  obtain ⟨b, hb', rfl⟩ := hθ.exists_mem_of_mem_stageGrade
    (MvPolynomial.map_surjective _ hR) (fun i hi ↦ (hV i).1 hi) hb
  refine ⟨(1 : R) ⊗ₜ[R'] (⟨b, hb'⟩ : T'.grade (n + 2)), ?_⟩
  have h := h0 (n + 1) (x - T'.differentialAt (n + 1) ⟨b, hb'⟩) (by
    change θ (x - T'.differential b) = 0
    rw [map_sub, hθd, hbx, sub_self])
  rw [TensorProduct.tmul_sub, sub_eq_zero] at h
  exact (congrArg ((1 : R) ⊗ₜ[R'] ·) (hcd (n + 1) ⟨b, hb'⟩)).trans h.symm

/-- Under the hypotheses of `exactAt_baseChangeComplex_of_exact_stage`,
$\operatorname{Tor}^{R'}_{n+1}(R,S)=H_{n+1}(F)=0$. -/
theorem isZero_tor_of_exact_stage (hφ' : Function.Surjective φ')
    (hR : Function.Surjective (algebraMap R' R))
    (hθ : T'.polynomial.IsCoefficientChange T.polynomial
      (MvPolynomial.map (algebraMap R' R)) e θ)
    (hd : ∀ j, θ (T'.differential (T'.polynomial.generator j)) =
      T.differential (T.polynomial.generator (e j)))
    (V : Finset T.polynomial.Variable) (hV : ∀ i, i ∈ V ↔ i ∈ Set.range e) (n : ℕ)
    (hex : ∀ a ∈ T.polynomial.stageGrade V (n + 1), T.differential a = 0 →
      ∃ b ∈ T.polynomial.stageGrade V (n + 2), T.differential b = a) :
    IsZero (((Tor (ModuleCat.{u} R') (n + 1)).obj (ModuleCat.of R' R)).obj (ModuleCat.of R' S)) :=
  ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    (exactAt_baseChangeComplex_of_exact_stage hφ' hR hθ hd V hV n hex)).of_iso
      (T'.torIsoHomologyBaseChange hφ' R (n + 1))

/-- Let $R'\to R$ be a surjection onto a Noetherian local ring with residue field `k`, let $F'$ be a
Tate resolution of `k` over $R'$ and `X` a minimal Tate resolution of `k` over `R` with finitely
many variables.  If the variables of $F'$ are among those of `X`, with the same boundaries, and
include those of degree one, then $\operatorname{Tor}^{R'}_p(R,k)=0$ for all large `p`.

These are the steps of the proof of the theorem of [Gul71] from "Every sub-`R`-algebra of `X`
containing `F` satisfies the assumptions" to "But $H(F)=\operatorname{Tor}^{R'}(k,R)$", where
$F=F'\otimes_{R'}R$ is the stage of `X` on the variables of $F'$. -/
theorem exists_forall_isZero_tor_of_finite [IsLocalRing R] [IsNoetherianRing R]
    {φ' : MvPolynomial PEmpty.{u + 1} R' →ₐ[R'] ResidueField R}
    {φ : MvPolynomial PEmpty.{u + 1} R →ₐ[R] ResidueField R}
    {T' : Resolution R' (ResidueField R) PEmpty.{u + 1} φ'}
    {T : Resolution R (ResidueField R) PEmpty.{u + 1} φ}
    (hmin : ∀ x, T.differential x ∈ idealSubmodule T.coefficient
      (maximalIdeal (MvPolynomial PEmpty.{u + 1} R)))
    [Finite T.polynomial.Variable] {e : T'.polynomial.Variable ↪ T.polynomial.Variable}
    {θ : T'.A →+* T.A} (hφ' : Function.Surjective φ')
    (hR : Function.Surjective (algebraMap R' R))
    (hθ : T'.polynomial.IsCoefficientChange T.polynomial
      (MvPolynomial.map (algebraMap R' R)) e θ)
    (hd : ∀ j, θ (T'.differential (T'.polynomial.generator j)) =
      T.differential (T.polynomial.generator (e j)))
    (h1 : ∀ i, T.polynomial.varDegree i = 1 → i ∈ Set.range e) :
    ∃ N, ∀ p, N < p → IsZero (((Tor (ModuleCat.{u} R') p).obj (ModuleCat.of R' R)).obj
      (ModuleCat.of R' (ResidueField R))) := by
  let V : Finset T.polynomial.Variable := (Set.toFinite (Set.range e)).toFinset
  have hV (i) : i ∈ V ↔ i ∈ Set.range e := Set.Finite.mem_toFinset _
  obtain ⟨N, hN⟩ := T.polynomial.exists_forall_exact_stage_of_finite T.differential
    T.exact_positive T.boundaryIdeal_eq_maximalIdeal hmin V
    (fun i hi ↦ (hV i).2 (h1 i hi)) fun i hi ↦ by
      obtain ⟨j, rfl⟩ := (hV i).1 hi
      exact hd j ▸ hθ.map_mem_stage (fun j ↦ (hV _).2 ⟨j, rfl⟩) _
  refine ⟨N, fun p hp ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hp)
  exact isZero_tor_of_exact_stage hφ' hR hθ hd V hV n (hN _ hp)

end DividedPowers.TateResolution.Resolution
