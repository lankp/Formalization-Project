/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableDifferential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DividedPowerAlgebra.TateResolution.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Extension
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Uniqueness
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.FiniteStage.DirectedColimit
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.FiniteStage.DividedPowerStructure

/-!
# Differentials on an extension by a set of divided power variables

Let `A` be a strictly graded-commutative nonnegatively graded algebra with a differential `dA`
and divided powers `γ` on its positive even part compatible with `dA`, and let `C` be the
algebra obtained from `A` by adjoining variables of positive degree — an exterior variable in
each odd degree, a divided-power variable in each even degree.  A family of cycles in `A`, the
one attached to a variable of degree `d` being of degree `d - 1`, then determines exactly one
differential on `C` which restricts to `dA` on the coefficients, sends each variable to its
cycle, and is again a divided-power differential graded algebra.

This is the statement of Tag 09PM for a whole set of variables at once; the single-variable case
is in `VariableDifferential.lean`, where the differential is written down by an explicit formula
in each of the two parities.  For a set of variables no such formula is available, and the file
carries two routes to the differential, under different hypotheses on the extension.

The first route handles variables of *arbitrary prescribed degrees* and obtains the differential
from the universal property of the extension: an algebra map `C → C⟨ε⟩` into the degree-one odd
extension of `C` whose first coordinate is the identity is precisely a degree-lowering
derivation of `C`, and compatibility of that map with the canonical divided powers of `C⟨ε⟩` is
precisely compatibility of the derivation with those of `C`.  The universal property supplies
such a map, because the corresponding map on coefficients is `a ↦ ι a + ε(ι (dA a)) T`, which is
multiplicative exactly by the Leibniz rule for `dA`.  This is
`existsUnique_differential_mixedDegreeSetVariableExtension`.

The second route handles the variables of a *single* degree `d`, with the extension packaged as
an `IsSetVariableExtension`, and needs no universal property.  There
`existsUnique_gradedDerivation_setVariableExtension` already extends a graded derivation across
the adjunction, with no cycle condition on the prescribed values — which is what the square-zero
lift of Tag 09PS needs, the lifted operator there not being square-zero — so all that remains is
to see that a family of *cycles* makes the extended derivation square-zero.  This is
`existsUnique_differential_setVariableExtension`, the form Tate's construction uses: its
inductive step adjoins variables of degree `n + 1` killing the cycles of degree `n`, and the
cycles of a degree are adjoined all at once.

## Main definitions

* `DividedPowers.TateResolution.signLinearMap` — the grading sign as an `R`-linear map.

## Main results

* `DividedPowers.TateResolution.existsUnique_differential_setVariableExtension` — a closed
  element of degree `d - 1` for each adjoined variable determines the unique
  divided-power-compatible differential on a set-variable divided power extension of degree `d`.
* `DividedPowers.TateResolution.comp_self_mul_of_mem_grade` — the square of a graded derivation
  of degree minus one is an *unsigned* derivation of degree minus two on homogeneous elements.
* `DividedPowers.TateResolution.IsSetVariableExtension.differential_sq_eq_zero` — the extension
  of a differential to a set-variable divided power extension, along a family of cycles, is
  square-zero.
* `DividedPowers.TateResolution.differential_mul_signRingHom` — the signed Leibniz rule in the
  sign-homomorphism form, valid on all of the algebra rather than only on homogeneous
  elements.
* `DividedPowers.TateResolution.differential_signRingHom` — a differential anticommutes with
  the grading sign.

## Implementation notes

For the prescribed-degree route the extension is not reconstructed: it enters through exactly
the data and the properties that the set-indexed construction of Tag 0F4I produces — a grading-
and divided-power-preserving coefficient map, variables homogeneous of their prescribed degrees,
the presentation of each element inside a finite-variable stage, and the universal mapping
property — so the result composes directly with `exists_setVariableDividedPowerExtension` and
does not depend on how that algebra was built.

Three of the four differential axioms, together with divided-power compatibility, are read off
from the universal map directly, and in a sign-homomorphism form that holds on all of the
algebra: the Leibniz rule comes from multiplicativity, the grading conditions from
grading-preservation, and `d (γₙ x) = d x · γₙ₋₁ x` from preservation of divided powers.  Only
square-zeroness, and the uniqueness half, need the presentation by finite stages: a stage is a
subring generated by the coefficients, the variables and the divided powers of the variables,
so the elements killed by `d ∘ d` — respectively the elements where two candidate
differentials agree — form a subring containing those generators, and therefore everything.

For the single-degree route square-zeroness is not proved by induction on the finite variable
stages, as the derivation itself is.  The square of a graded derivation satisfies the *unsigned*
Leibniz rule — the two cross terms `± d x · d y` cancel — so the elements it kills form a
subring once homogeneous components are taken into account, and it is enough to check the
generators of a finite variable stage: the coefficients, the variables, and the divided powers
of the variables.  The set `{x | ∀ m, D (D (xₘ)) = 0}` quantified over homogeneous components,
rather than `{x | D (D x) = 0}`, is what makes that a subring: closure under multiplication
needs both factors decomposed into homogeneous pieces, and a vanishing square on an element does
not by itself give a vanishing square on its components.

On a divided power of a variable the computation closes after two steps rather than by
recursion: `D (γₙ T) = D T · γₙ₋₁ T` and `D T = ι (ev j)` is homogeneous of the odd degree
`d - 1` whenever `T` has a nonzero divided power at all, so the only surviving term carries the
square of an odd homogeneous element, which vanishes.

We use the homological, nonnegative grading convention.

## References

* [Stacks Project, Tag 09PM](https://stacks.math.columbia.edu/tag/09PM)
* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w z

section Sign

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

/-- The grading sign, as an `R`-linear map. -/
public noncomputable def signLinearMap (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (q : ℕ) :
    A →ₗ[R] A where
  toFun := signRingHom 𝒜 q
  map_add' := map_add _
  map_smul' r x := by
    change signRingHom 𝒜 q (r • x) = r • signRingHom 𝒜 q x
    rw [Algebra.smul_def, map_mul,
      signRingHom_of_mem 𝒜 q 0 (SetLike.algebraMap_mem_graded 𝒜 r)]
    simp [Algebra.smul_def]

/-- The grading sign as a linear map agrees with the grading sign. -/
@[simp]
public theorem signLinearMap_apply (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (q : ℕ) (x : A) :
    signLinearMap 𝒜 q x = signRingHom 𝒜 q x := rfl

/-- Applying the grading sign twice is the identity. -/
@[simp]
public theorem signRingHom_signRingHom (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (q : ℕ)
    (x : A) : signRingHom 𝒜 q (signRingHom 𝒜 q x) = x :=
  signRingHom_involutive 𝒜 q x

/-- The grading sign preserves every homogeneous piece. -/
public theorem signRingHom_mem (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (q m : ℕ) {x : A}
    (hx : x ∈ 𝒜 m) : signRingHom 𝒜 q x ∈ 𝒜 m := by
  rw [signRingHom_of_mem 𝒜 q m hx]
  exact (𝒜 m).smul_mem _ hx

/-- The signed Leibniz rule, in the sign-homomorphism form valid on all of `A`. -/
public theorem differential_mul_signRingHom (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (dA : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 dA] (x y : A) :
    dA (x * y) = dA x * y + signRingHom 𝒜 1 x * dA y := by
  classical
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i x =>
      induction y using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous j y =>
          rw [IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) x.2 y.2,
            signRingHom_of_mem 𝒜 1 i x.2, one_mul, smul_mul_assoc]
      | add y y' ih ih' =>
          simp only [mul_add, map_add, ih, ih']
          abel
  | add x x' ih ih' =>
      simp only [add_mul, map_add, ih, ih']
      abel

/-- The grading sign anticommutes with any degree-lowering map.  Only the two grading axioms
of a differential are used, so this is available before square-zeroness is known. -/
public theorem signRingHom_comm_of_lowersDegree (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (dA : A →ₗ[R] A) (hzero : ∀ {x : A}, x ∈ 𝒜 0 → dA x = 0)
    (hmem : ∀ {n : ℕ} {x : A}, x ∈ 𝒜 (n + 1) → dA x ∈ 𝒜 n) (x : A) :
    dA (signRingHom 𝒜 1 x) = - signRingHom 𝒜 1 (dA x) := by
  classical
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i x =>
      cases i with
      | zero =>
          rw [signRingHom_of_mem 𝒜 1 0 x.2, map_smul, hzero x.2]
          simp
      | succ i =>
          rw [signRingHom_of_mem 𝒜 1 (i + 1) x.2, map_smul,
            signRingHom_of_mem 𝒜 1 i (hmem x.2)]
          simp only [one_mul, pow_succ]
          module
  | add x x' ih ih' =>
      simp only [map_add, ih, ih']
      abel

/-- The grading sign anticommutes with the differential. -/
public theorem differential_signRingHom (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (dA : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 dA] (x : A) :
    dA (signRingHom 𝒜 1 x) = - signRingHom 𝒜 1 (dA x) :=
  signRingHom_comm_of_lowersDegree 𝒜 dA IsDifferentialGradedAlgebra.d_grade_zero
    IsDifferentialGradedAlgebra.d_mem x

end Sign

section Shift

attribute [local implicit_reducible] TwistedModule

variable {R : Type u} {A : Type v} {C : Type z}
variable [CommRing R] [Ring A] [Ring C] [Algebra R A] [Algebra R C]

/-- A grading-preserving algebra map commutes with the grading sign. -/
public theorem algHom_signRingHom (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (𝒞 : ℕ → Submodule R C) [GradedAlgebra 𝒞] (ι : A →ₐ[R] C)
    (hι : ∀ (m : ℕ) (a : A), a ∈ 𝒜 m → ι a ∈ 𝒞 m) (q : ℕ) (a : A) :
    ι (signRingHom 𝒜 q a) = signRingHom 𝒞 q (ι a) := by
  classical
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous m a =>
      rw [signRingHom_of_mem 𝒜 q m a.2, signRingHom_of_mem 𝒞 q m (hι m _ a.2), map_smul]
  | add a a' ih ih' => simp only [map_add, ih, ih']

end Shift

section Square

variable {R : Type u} {C : Type v} [CommRing R] [Ring C] [Algebra R C]
  (Cᵢ : ℕ → Submodule R C) [GradedAlgebra Cᵢ] (D : C →ₗ[R] C) [IsGradedDerivation Cᵢ D]

/-- **The square of a graded derivation is an unsigned derivation.** For homogeneous `x` and `y`
the two cross terms of the twice-applied Leibniz rule carry the signs `(-1) ^ (i - 1)` and
`(-1) ^ i`, which cancel, so no sign survives. This is what makes the elements killed by
`D ∘ D` closed under multiplication. -/
public theorem comp_self_mul_of_mem_grade {i k : ℕ} {x y : C}
    (hx : x ∈ Cᵢ i) (hy : y ∈ Cᵢ k) :
    D (D (x * y)) = D (D x) * y + x * D (D y) := by
  have hsign : ∀ m : ℕ, (-1 : R) ^ (m + 1) = -(-1 : R) ^ m := fun m => by
    rw [pow_succ, mul_neg_one]
  have hsq : ∀ m : ℕ, (-1 : R) ^ m * (-1 : R) ^ m = 1 := fun m => by
    rw [← mul_pow]; simp
  match i, k with
  | 0, 0 =>
      have hDx : D x = 0 := IsGradedDerivation.d_grade_zero (𝒜 := Cᵢ) (d := D) hx
      have hDy : D y = 0 := IsGradedDerivation.d_grade_zero (𝒜 := Cᵢ) (d := D) hy
      rw [IsGradedDerivation.leibniz (𝒜 := Cᵢ) (d := D) hx hy, hDx, hDy]
      simp
  | 0, k + 1 =>
      have hDx : D x = 0 := IsGradedDerivation.d_grade_zero (𝒜 := Cᵢ) (d := D) hx
      have hDy : D y ∈ Cᵢ k := IsGradedDerivation.d_mem (𝒜 := Cᵢ) (d := D) hy
      rw [IsGradedDerivation.leibniz (𝒜 := Cᵢ) (d := D) hx hy, hDx, zero_mul, zero_add,
        pow_zero, one_smul, IsGradedDerivation.leibniz (𝒜 := Cᵢ) (d := D) hx hDy, hDx,
        zero_mul, zero_add, pow_zero, one_smul]
      simp
  | i + 1, 0 =>
      have hDx : D x ∈ Cᵢ i := IsGradedDerivation.d_mem (𝒜 := Cᵢ) (d := D) hx
      have hDy : D y = 0 := IsGradedDerivation.d_grade_zero (𝒜 := Cᵢ) (d := D) hy
      rw [IsGradedDerivation.leibniz (𝒜 := Cᵢ) (d := D) hx hy, hDy, mul_zero, smul_zero,
        add_zero, IsGradedDerivation.leibniz (𝒜 := Cᵢ) (d := D) hDx hy, hDy, mul_zero,
        smul_zero, add_zero]
      simp
  | i + 1, k + 1 =>
      have hDx : D x ∈ Cᵢ i := IsGradedDerivation.d_mem (𝒜 := Cᵢ) (d := D) hx
      have hDy : D y ∈ Cᵢ k := IsGradedDerivation.d_mem (𝒜 := Cᵢ) (d := D) hy
      rw [IsGradedDerivation.leibniz (𝒜 := Cᵢ) (d := D) hx hy, map_add, map_smul,
        IsGradedDerivation.leibniz (𝒜 := Cᵢ) (d := D) hDx hy,
        IsGradedDerivation.leibniz (𝒜 := Cᵢ) (d := D) hx hDy, smul_add, smul_smul, hsq,
        one_smul, hsign i, neg_smul, add_assoc, add_neg_cancel_left]

/-- A graded derivation compatible with the divided powers squares to zero on every divided power
of `t` once `D t = ε` is a cycle: the only surviving term carries the square of the odd
homogeneous element `ε`. -/
private theorem comp_self_dpow_eq_zero [IsStrictlyGradedComm Cᵢ] (δ : DividedPowerStructure Cᵢ)
    [IsCompatibleWithDifferential δ D] {m : ℕ} {t ε : C} (ht : t ∈ Cᵢ m) (hε : ε ∈ Cᵢ (m - 1))
    (hDt : D t = ε) (hDε : D ε = 0) (n : ℕ) : D (D (δ.dpow n t)) = 0 := by
  have hone : D (1 : C) = 0 :=
    IsGradedDerivation.d_grade_zero (𝒜 := Cᵢ) (d := D) (SetLike.one_mem_graded Cᵢ)
  by_cases hpos : t ∈ positiveEvenPart Cᵢ
  · rcases positiveEven_homogeneous_eq_zero_or_grade Cᵢ ht hpos with hz | ⟨e, he⟩
    · rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        rw [δ.dpow_zero hpos, hone, map_zero]
      · rw [hz, δ.dpow_zero_eq_zero (by omega : n ≠ 0), map_zero, map_zero]
    · have hevC : ε ∈ Cᵢ (2 * e + 1) := by
        rwa [he, show 2 * (e + 1) - 1 = 2 * e + 1 by omega] at hε
      have hevsq : ε * ε = 0 := by
        have h := IsStrictlyGradedComm.odd_sq_zero (𝒜 := Cᵢ) (d := e) hevC
        rwa [pow_two] at h
      -- Every divided power of the variable is homogeneous.
      have hhom : ∀ k : ℕ, ∃ p : ℕ, δ.dpow k t ∈ Cᵢ p := by
        intro k
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          exact ⟨0, by rw [δ.dpow_zero hpos]; exact SetLike.one_mem_graded Cᵢ⟩
        · exact ⟨2 * k * (e + 1), δ.dpow_mem_grade (by omega : k ≠ 0) hpos (he ▸ ht)⟩
      -- The divided power formula, available for every positive index.
      have hform : ∀ k : ℕ, k ≠ 0 → D (δ.dpow k t) = ε * δ.dpow (k - 1) t := by
        intro k hk
        rw [IsCompatibleWithDifferential.d_dpow (γ := δ) (d := D) hk hpos, hDt]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        rw [δ.dpow_zero hpos, hone, map_zero]
      · obtain ⟨p, hp⟩ := hhom (n - 1)
        rw [hform n (by omega), IsGradedDerivation.leibniz (𝒜 := Cᵢ) (d := D) hevC hp, hDε,
          zero_mul, zero_add]
        rcases Nat.lt_or_ge n 2 with hn2 | hn2
        · have hn1 : n - 1 = 0 := by omega
          rw [hn1, δ.dpow_zero hpos, hone, mul_zero, smul_zero]
        · rw [hform (n - 1) (by omega), ← mul_assoc, hevsq, zero_mul, smul_zero]
  · rw [δ.dpow_null hpos, map_zero, map_zero]

end Square

section SetVariable

open EvenVariableAlgebra OddVariableExtension

variable {R : Type u} {A : Type v} {C : Type z} {J : Type w}
  [CommRing R] [Ring A] [Algebra R A] [Ring C] [Algebra R C]
  (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  (γ : DividedPowerStructure Aᵢ)
  (Cᵢ : ℕ → Submodule R C) [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
  (δ : DividedPowerStructure Cᵢ)
  (ι : A →ₐ[R] C) (T : J → C) (d : ℕ) (hd : 0 < d)

/-- **The extension of a differential along a family of cycles is square-zero.** The graded
derivation extending a differential `dA` to a set-variable divided power extension, with a cycle
of degree `d - 1` prescribed as the value on each adjoined variable, satisfies `D ∘ D = 0`.

This is the content missing from
`DividedPowers.TateResolution.existsUnique_gradedDerivation_setVariableExtension`, whose
prescribed values carry no cycle condition and whose conclusion is therefore only a graded
derivation. -/
public theorem IsSetVariableExtension.differential_sq_eq_zero
    (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd)
    (dA : A →ₗ[R] A) [IsDifferentialGradedAlgebra Aᵢ dA]
    (ev : J → A) (hev : ∀ j : J, ev j ∈ Aᵢ (d - 1)) (hcycle : ∀ j : J, dA (ev j) = 0)
    (D : C →ₗ[R] C) [IsGradedDerivation Cᵢ D] [IsCompatibleWithDifferential δ D]
    (hDι : ∀ a : A, D (ι a) = ι (dA a)) (hDT : ∀ j : J, D (T j) = ι (ev j))
    (x : C) : D (D x) = 0 := by
  classical
  -- The elements all of whose homogeneous components are killed by `D ∘ D`.
  let W : Subring C :=
    { carrier := {y : C | ∀ m : ℕ, D (D (gradedPart Cᵢ y m)) = 0}
      zero_mem' := fun m => by rw [gradedPart_zero, map_zero, map_zero]
      one_mem' := fun m => by
        rcases eq_or_ne m 0 with hm | hm
        · subst hm
          rw [gradedPart_of_mem_same Cᵢ (SetLike.one_mem_graded Cᵢ),
            IsGradedDerivation.d_grade_zero (𝒜 := Cᵢ) (d := D) (SetLike.one_mem_graded Cᵢ),
            map_zero]
        · rw [gradedPart_of_mem_ne Cᵢ (SetLike.one_mem_graded Cᵢ) (Ne.symm hm), map_zero,
            map_zero]
      add_mem' := fun {y z} hy hz m => by
        rw [gradedPart_add, map_add, map_add, hy m, hz m, add_zero]
      neg_mem' := fun {y} hy m => by rw [gradedPart_neg, map_neg, map_neg, hy m, neg_zero]
      mul_mem' := fun {y z} hy hz m => by
        obtain ⟨s, hs⟩ := exists_gradedPart_decomposition Cᵢ y
        obtain ⟨t, ht⟩ := exists_gradedPart_decomposition Cᵢ z
        rw [hs, ht, gradedPart_mul_sum, map_sum, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_sum, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rcases eq_or_ne (i + k) m with hik | hik
        · rw [gradedPart_mul_homogeneous Cᵢ (gradedPart_mem Cᵢ y i) (gradedPart_mem Cᵢ z k) hik,
            comp_self_mul_of_mem_grade Cᵢ D (gradedPart_mem Cᵢ y i) (gradedPart_mem Cᵢ z k),
            hy i, hz k, zero_mul, mul_zero, add_zero]
        · rw [gradedPart_mul_homogeneous_of_ne Cᵢ (gradedPart_mem Cᵢ y i)
            (gradedPart_mem Cᵢ z k) hik, map_zero, map_zero] }
  -- The generators of a finite variable stage lie in `W`.
  have hstage : ∀ S : Finset J, finiteVariableStage δ ι T S ≤ W := by
    intro S
    refine Subring.closure_le.2 ?_
    rintro y (⟨a, rfl⟩ | ⟨i, -, rfl | ⟨n, rfl⟩⟩) m
    · rw [gradedPart_algHom Aᵢ Cᵢ ι hC.coefficient_grade a m, hDι, hDι,
        IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := Aᵢ) (d := dA), map_zero]
    · rcases eq_or_ne m d with hm | hm
      · subst hm
        rw [gradedPart_of_mem_same Cᵢ (hC.generator_mem i), hDT, hDι, hcycle]
        simp
      · rw [gradedPart_of_mem_ne Cᵢ (hC.generator_mem i) (Ne.symm hm), map_zero, map_zero]
    · obtain ⟨p, hp⟩ := hC.exists_mem_grade_dpow_generator i n
      rcases eq_or_ne p m with hpm | hpm
      · subst hpm
        rw [gradedPart_of_mem_same Cᵢ hp]
        exact comp_self_dpow_eq_zero Cᵢ D δ (hC.generator_mem i)
          (hC.coefficient_grade (d - 1) (ev i) (hev i)) (hDT i)
          (by rw [hDι, hcycle, map_zero]) n
      · rw [gradedPart_of_mem_ne Cᵢ hp hpm, map_zero, map_zero]
  -- An element lies in some finite variable stage, hence in `W`; decomposing it finishes.
  obtain ⟨S, hS⟩ := hC.finite_support x
  obtain ⟨s, hs⟩ := exists_gradedPart_decomposition Cᵢ x
  rw [hs, map_sum, map_sum]
  exact Finset.sum_eq_zero fun m _ => hstage S hS m

/-- **The differential of a set-variable divided power extension**, the set-indexed form of
Tag 09PM. A differential on the coefficient algebra, compatible with its divided powers,
together with a *cycle* of degree `d - 1` prescribed as the value on each adjoined variable of
degree `d`, determines the unique divided-power-compatible differential on the extension.

This is the inductive step of Tate's construction: at a stage whose cycles in degree `n` are to
be killed, the variables adjoined in degree `n + 1` are indexed by those cycles, and the cycle
condition is exactly what makes the extended operator square-zero.

The variant for variables of arbitrary prescribed degrees, which instead needs the universal
property of the extension, is
`existsUnique_differential_mixedDegreeSetVariableExtension`. -/
@[stacks 09PM "set of variables"]
public theorem existsUnique_differential_setVariableExtension
    (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd)
    (dA : A →ₗ[R] A) [IsDifferentialGradedAlgebra Aᵢ dA] [IsCompatibleWithDifferential γ dA]
    (ev : J → A) (hev : ∀ j : J, ev j ∈ Aᵢ (d - 1)) (hcycle : ∀ j : J, dA (ev j) = 0) :
    ∃! D : C →ₗ[R] C,
      IsDifferentialGradedAlgebra Cᵢ D ∧ (∀ a : A, D (ι a) = ι (dA a)) ∧
        (∀ j : J, D (T j) = ι (ev j)) ∧ IsCompatibleWithDifferential δ D := by
  obtain ⟨D, hD, hDuniq⟩ := existsUnique_gradedDerivation_setVariableExtension Aᵢ γ Cᵢ δ ι T
    d hd hC dA ev hev
  let : IsGradedDerivation Cᵢ D := hD.1
  let : IsCompatibleWithDifferential δ D := hD.2.2.2
  refine ⟨D, ⟨IsGradedDerivation.of_d_sq_zero Cᵢ D (IsSetVariableExtension.differential_sq_eq_zero
    Aᵢ γ Cᵢ δ ι T d hd hC dA ev hev hcycle D hD.2.1 hD.2.2.1), hD.2.1, hD.2.2.1, hD.2.2.2⟩, ?_⟩
  intro D' hD'
  let : IsDifferentialGradedAlgebra Cᵢ D' := hD'.1
  exact hDuniq D' ⟨inferInstance, hD'.2.1, hD'.2.2.1, hD'.2.2.2⟩

end SetVariable

end DividedPowers.TateResolution

end
