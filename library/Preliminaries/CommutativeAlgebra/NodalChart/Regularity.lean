/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/NodalChart/Regularity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.NodalChart.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Blowup.Defs
public import Preliminaries.MoreOnAlgebra.Derivation.Regularity
import all Preliminaries.MoreOnAlgebra.Derivation.Regularity
public import SchemeTheory.PropertiesOfSchemes.Regular
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.PicardSchemesOfCurves.SmoothCurveLocalDimension
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.RegularLocalRing.Polynomial

/-!
# Regularity of the standard nodal model `R[x, y]/(xy - πⁿ)`

Over a discrete valuation ring `R` with uniformizer `π` the standard nodal model
`R[x, y]/(xy - πⁿ)` is regular exactly when `n ≤ 1`. The threshold is the origin, the closed
point cut out by `(π, x, y)`: the nodal equation `xy - πⁿ` lies in the square of that maximal
ideal precisely when `n ≥ 2`, and away from the origin one of the two partial derivatives of the
equation is invertible.

The two halves are proved from one criterion for a hypersurface quotient `A ⧸ (f)` of a regular
ring, applied at each prime: the quotient of a regular local ring by a nonzerodivisor `f` is
regular when `f ∉ 𝔪²` and is *never* regular when `f ∈ 𝔪²`. The second direction is the
embedding-dimension count in the form that avoids computing either side: cutting by an element of
`𝔪²` cannot lower the minimal number of generators of the maximal ideal (Nakayama), while it does
lower the Krull dimension by one.

## Main results

* `DCAG.spanFinrank_maximalIdeal_le_of_ker_le_sq` — a surjection of local rings whose kernel
  lies in `𝔪²` does not decrease the minimal number of generators of the maximal ideal.
* `DCAG.not_isRegularLocalRing_quotient_span_singleton_of_mem_sq` — a regular local ring cut by
  a nonzerodivisor inside `𝔪²` is not regular.
* `DCAG.nodalOriginIdeal` and `DCAG.isMaximal_nodalOriginIdeal` — the origin `(π, x, y)`.

## Implementation notes

The regularity criterion is applied prime by prime. For a prime `p` of `R[x, y]` containing
`xy - πⁿ` there are three cases. If `x ∉ p` or `y ∉ p` then `∂/∂y` resp. `∂/∂x` sends the
equation outside `p`, and a derivation taking a value outside `p` certifies `f ∉ 𝔪ₚ²`; this is
where the exponent plays no role. If both `x ∈ p` and `y ∈ p` then `π ∈ p` as well, so `p`
contains — hence, the origin ideal being maximal, equals — `(π, x, y)`. There the computation is
the only place the uniformizer is used: `π ∉ 𝔪²` because evaluation of both coordinates at zero
carries `(π, x, y)` into `(π)` and is the exact preimage of `(π)`, so a relation `s·π ∈ (π, x, y)²`
with `s ∉ (π, x, y)` would give `π ∈ (π²)` in `R`.

For `n ≥ 2` the equation lies in the square of the origin ideal, which is what the negative
direction consumes; the scheme-level statement is obtained at the point of `Spec` given by the
image of the origin, whose stalk is the localization by
`AlgebraicGeometry.StructureSheaf.stalkIso`.

The localization plumbing — that `Localization.AtPrime q` of `A ⧸ (f)` is the quotient of
`Localization.AtPrime p` by `(f)`, for `p` the contraction of `q` — is shared by both directions
and isolated in a private lemma.

## References

* [Stacks Project, Tag 0CDC](https://stacks.math.columbia.edu/tag/0CDC)
* [Stacks Project, Tag 07PF](https://stacks.math.columbia.edu/tag/07PF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing MvPolynomial

universe u

namespace DCAG

/-! ### Minimal numbers of generators under a quotient -/

private theorem nakayama_maximalIdeal_le {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {N : Ideal A} (h : maximalIdeal A ≤ N ⊔ maximalIdeal A ^ 2) :
    maximalIdeal A ≤ N := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge ?_
  refine h.trans (sup_le_sup_left (le_of_eq ?_) N)
  rw [Ideal.smul_eq_mul, pow_two]

/-- **Cutting by an element of `𝔪²` does not lower the embedding dimension.** If the kernel of a
surjection of local rings is contained in the square of the maximal ideal, then the minimal
number of generators of the maximal ideal does not drop. -/
public theorem spanFinrank_maximalIdeal_le_of_ker_le_sq
    {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsNoetherianRing A]
    [IsLocalRing B] (φ : A →+* B) (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ ≤ maximalIdeal A ^ 2) :
    (maximalIdeal A).spanFinrank ≤ (maximalIdeal B).spanFinrank := by
  classical
  let _ := IsLocalHom.of_surjective φ hφ
  let _ : IsNoetherianRing B := isNoetherianRing_of_surjective A B φ hφ
  obtain ⟨t, htcard, htspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (IsNoetherian.noetherian (maximalIdeal B))
  obtain ⟨s, hscard, hs⟩ :
      ∃ s : Finset A, s.card ≤ t.card ∧ φ '' (↑s : Set A) = (↑t : Set B) := by
    refine ⟨t.image (Function.surjInv hφ), Finset.card_image_le, ?_⟩
    rw [Finset.coe_image, ← Set.image_comp]
    exact (Set.image_congr' (fun b ↦ Function.surjInv_eq hφ b)).trans (Set.image_id _)
  obtain ⟨N, hN⟩ : ∃ N : Ideal A, N = Ideal.span (↑s : Set A) := ⟨_, rfl⟩
  have hmapN : Ideal.map φ N = maximalIdeal B := by
    rw [hN, Ideal.map_span, hs]
    exact htspan
  have hmA : Ideal.comap φ (maximalIdeal B) = maximalIdeal A := maximalIdeal_comap φ
  have hcomap : N ⊔ RingHom.ker φ = maximalIdeal A := by
    rw [← hmA, ← hmapN, Ideal.comap_map_of_surjective φ hφ]
    rfl
  have hNle : N ≤ maximalIdeal A := le_sup_left.trans hcomap.le
  have hsup : maximalIdeal A ≤ N ⊔ maximalIdeal A ^ 2 :=
    hcomap.ge.trans (sup_le le_sup_left (hker.trans le_sup_right))
  have heq : maximalIdeal A = N := le_antisymm (nakayama_maximalIdeal_le hsup) hNle
  calc (maximalIdeal A).spanFinrank
      = (Ideal.span (↑s : Set A)).spanFinrank := by rw [heq, hN]
    _ ≤ (↑s : Set A).ncard :=
        Submodule.spanFinrank_span_le_ncard_of_finite s.finite_toSet
    _ = s.card := Set.ncard_coe_finset _
    _ ≤ t.card := hscard
    _ = (maximalIdeal B).spanFinrank := htcard

/-- **A regular local ring cut by a nonzerodivisor inside `𝔪²` is not regular.** The quotient has
Krull dimension one less, while its maximal ideal needs at least as many generators. -/
public theorem not_isRegularLocalRing_quotient_span_singleton_of_mem_sq
    {A : Type u} [CommRing A] [IsRegularLocalRing A] {x : A}
    (hnzd : x ∈ nonZeroDivisors A) (hx2 : x ∈ maximalIdeal A ^ 2) :
    ¬ IsRegularLocalRing (A ⧸ Ideal.span {x}) := by
  intro hreg
  have hx : x ∈ maximalIdeal A := Ideal.pow_le_self two_ne_zero hx2
  let _ : Nontrivial (A ⧸ Ideal.span {x}) := nontrivial_quotient_span_singleton hx
  let _ : IsLocalRing (A ⧸ Ideal.span {x}) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {x})) ≤ maximalIdeal A ^ 2 := by
    rw [Ideal.mk_ker, Ideal.span_le]
    simpa using hx2
  have hsf := spanFinrank_maximalIdeal_le_of_ker_le_sq
    (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective hker
  have hdim : ringKrullDim (A ⧸ Ideal.span {x}) + 1 = ringKrullDim A :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hnzd hx
  have hA : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have hB : ((maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞)
      = ringKrullDim (A ⧸ Ideal.span {x}) :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have hcast : (((maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞)
      = (((maximalIdeal A).spanFinrank : ℕ) : WithBot ℕ∞) := by
    push_cast
    rw [hA, hB, hdim]
  have hnat : (maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank + 1
      = (maximalIdeal A).spanFinrank := by exact_mod_cast hcast
  omega

/-! ### The hypersurface criterion -/

/-- `Spec` of a regular ring is a regular scheme. -/
public theorem isRegular_spec_of_isRegularRing (A : Type u) [CommRing A] [IsRegularRing A] :
    IsRegular (Spec (CommRingCat.of A)) := fun _ ↦
  ⟨⟨⊤, isAffineOpen_top _⟩, trivial,
    IsRegularRing.of_ringEquiv
      (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.symm⟩

/-! ### The origin of the standard nodal model -/

variable {R : Type u} [CommRing R]

/-- Evaluation of both coordinates of `R[x, y]` at zero. -/
public def nodalEvalZero (R : Type u) [CommRing R] : MvPolynomial (Fin 2) R →+* R :=
  MvPolynomial.eval (fun _ ↦ 0)

@[simp] public theorem nodalEvalZero_C (r : R) : nodalEvalZero R (C r) = r := by
  simp [nodalEvalZero]

@[simp] public theorem nodalEvalZero_X (i : Fin 2) : nodalEvalZero R (X i) = 0 := by
  simp [nodalEvalZero]

public theorem surjective_nodalEvalZero : Function.Surjective (nodalEvalZero R) :=
  fun r ↦ ⟨C r, by simp⟩

private theorem sub_C_nodalEvalZero_mem (g : MvPolynomial (Fin 2) R) :
    g - C (nodalEvalZero R g) ∈
      Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) R)) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      have hpq : p + q - C (nodalEvalZero R (p + q))
          = (p - C (nodalEvalZero R p)) + (q - C (nodalEvalZero R q)) := by
        rw [map_add, map_add]
        ring
      rw [hpq]
      exact add_mem hp hq
  | mul_X p i hp =>
      have h0 : nodalEvalZero R (p * X i) = 0 := by simp [map_mul]
      rw [h0, map_zero, sub_zero]
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- The ideal `(π, x, y)` of the origin of the standard nodal model. -/
public def nodalOriginIdeal (R : Type u) [CommRing R] (π : R) :
    Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span ({C π, X 0, X 1} : Set (MvPolynomial (Fin 2) R))

public theorem C_mem_nodalOriginIdeal (π : R) : C π ∈ nodalOriginIdeal R π :=
  Ideal.subset_span (Or.inl rfl)

public theorem X_mem_nodalOriginIdeal (π : R) (i : Fin 2) : X i ∈ nodalOriginIdeal R π := by
  refine Ideal.subset_span ?_
  fin_cases i
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The product of the two coordinates lies in the square of the origin ideal. -/
private theorem X_mul_X_mem_sq_nodalOriginIdeal (π : R) :
    (X 0 * X 1 : MvPolynomial (Fin 2) R) ∈ nodalOriginIdeal R π ^ 2 := by
  rw [pow_two]
  exact Ideal.mul_mem_mul (X_mem_nodalOriginIdeal π 0) (X_mem_nodalOriginIdeal π 1)

/-- The origin ideal is the preimage of `(π)` under evaluation of the coordinates at zero. -/
public theorem nodalOriginIdeal_eq_comap (π : R) :
    nodalOriginIdeal R π = Ideal.comap (nodalEvalZero R) (Ideal.span {π}) := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun g hg ↦ ?_
  · rintro z (rfl | rfl | rfl)
    · simp
    · simp
    · simp
  · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hg)
    have hC : C (nodalEvalZero R g) ∈ nodalOriginIdeal R π := by
      rw [← hr, map_mul]
      exact Ideal.mul_mem_left _ _ (C_mem_nodalOriginIdeal π)
    have hrest : g - C (nodalEvalZero R g) ∈ nodalOriginIdeal R π := by
      refine Ideal.span_mono ?_ (sub_C_nodalEvalZero_mem g)
      intro z hz
      rcases hz with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    simpa using add_mem hC hrest

/-- The origin ideal is maximal as soon as `(π)` is maximal in `R`. -/
public theorem isMaximal_nodalOriginIdeal {π : R} (hπ : (Ideal.span {π}).IsMaximal) :
    (nodalOriginIdeal R π).IsMaximal := by
  rw [nodalOriginIdeal_eq_comap]
  have _ := hπ
  exact Ideal.comap_isMaximal_of_surjective _ surjective_nodalEvalZero

/-! ### The nodal equation at a prime -/

/-- For exponent at least two the nodal equation lies in the square of the origin ideal. -/
public theorem nodalEquation_mem_sq_nodalOriginIdeal (π : R) {n : ℕ} (hn : 2 ≤ n) :
    nodalEquation R (π ^ n) ∈ nodalOriginIdeal R π ^ 2 := by
  rw [nodalEquation_def]
  refine sub_mem ?_ ?_
  · exact X_mul_X_mem_sq_nodalOriginIdeal π
  · rw [map_pow]
    exact Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow (C_mem_nodalOriginIdeal π) n)

/-! ### Non-vacuity

The hypothesis set — a discrete valuation ring with an irreducible element — is inhabited by the
`2`-adic integers, and the two statements above are instantiated there. They have opposite
truth values at `n = 1` and `n = 2` over the *same* ring, so neither is vacuous and the exponent
threshold is a property of the models, not an artifact of the hypotheses. -/

end DCAG

end
