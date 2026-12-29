/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/Finiteness/TensorProductPi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finitely generated modules and direct products

## Main results

* `Module.Finite.tfae_piRightHom_surjective`: `M` is finitely generated if and only if
  `M ⊗ ∏ Q α → ∏ (M ⊗ Q α)` is surjective for all families `Q`, for all constant families, or for
  all powers of `R`.

## References

* [Stacks Project, Tag 059J](https://stacks.math.columbia.edu/tag/059J)
-/

@[expose] public section

universe u v

namespace DCAG.Module.FinitenessViaProducts

open Function LinearMap TensorProduct

section Forward

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- If the finite family `x : ι → M` generates `M`, then every element of `M ⊗[R] Q` is of the
form `∑ i, x i ⊗ₜ q i`: the elementwise form of the surjectivity of `(ι → R) ⊗[R] Q → M ⊗[R] Q`. -/
private lemma exists_fun_eq_sum_tmul {ι : Type*} [Fintype ι] {x : ι → M}
    (hx : Submodule.span R (Set.range x) = ⊤) (Q : Type*) [AddCommGroup Q] [Module R Q]
    (t : M ⊗[R] Q) : ∃ q : ι → Q, t = ∑ i, x i ⊗ₜ[R] q i := by
  induction t with
  | tmul y p =>
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
        (hx.ge (Submodule.mem_top : y ∈ ⊤))
      refine ⟨fun i => c i • p, ?_⟩
      rw [← hc, sum_tmul]
      exact Finset.sum_congr rfl fun i _ => smul_tmul _ _ _
  | add t₁ t₂ h₁ h₂ =>
      obtain ⟨q₁, rfl⟩ := h₁
      obtain ⟨q₂, rfl⟩ := h₂
      exact ⟨q₁ + q₂, by simp [tmul_add, Finset.sum_add_distrib]⟩

/-- (1) ⇒ (2): for a finitely generated `M` the comparison map
`M ⊗[R] (∀ α, Q α) → ∀ α, M ⊗[R] Q α` is surjective. -/
private lemma surjective_piRightHom_of_finite [Module.Finite R M] {A : Type*} (Q : A → Type*)
    [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)] : Surjective (piRightHom R R M Q) := by
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := R) (M := M)
  intro g
  choose q hq using fun α => exists_fun_eq_sum_tmul hx (Q α) (g α)
  refine ⟨∑ i, x i ⊗ₜ[R] fun α => q α i, funext fun α => ?_⟩
  rw [map_sum, Finset.sum_apply]
  simpa using (hq α).symm

end Forward

section Scalar

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The map `M ⊗[R] R^A → M^A` of item 4 is the comparison map of items 2 and 3 for the constant
family `R`, read through `M ⊗[R] R ≃ₗ[R] M`. -/
private lemma piScalarRightHom_eq_comp_piRightHom (A : Type*) :
    piScalarRightHom R R M A =
      (LinearEquiv.piCongrRight fun _ : A ↦ TensorProduct.rid R M).toLinearMap ∘ₗ
        piRightHom R R M fun _ : A ↦ R :=
  TensorProduct.ext' fun y r => funext fun _ => by simp

/-- Item 4 of Stacks 059J is item 3 for the constant family `R`. -/
private lemma surjective_piScalarRightHom_iff (A : Type*) :
    Surjective (piScalarRightHom R R M A) ↔ Surjective (piRightHom R R M fun _ : A ↦ R) := by
  rw [piScalarRightHom_eq_comp_piRightHom]
  exact (LinearEquiv.piCongrRight fun _ : A ↦ TensorProduct.rid R M).toEquiv.comp_surjective _

end Scalar

section Eval

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- Evaluation of the homomorphisms in a submodule `Q` of `M →ₗ[R] N`, as a linear map
`M ⊗[R] Q →ₗ[R] N`; on pure tensors it is `y ⊗ₜ q ↦ q y`. -/
@[sga "5 IIIB 5.0" "special case"]
private noncomputable def homEval (Q : Submodule R (M →ₗ[R] N)) : M ⊗[R] Q →ₗ[R] N :=
  TensorProduct.lift (LinearMap.applyₗ.compl₂ Q.subtype)

private lemma homEval_tmul (Q : Submodule R (M →ₗ[R] N)) (y : M) (q : Q) :
    homEval Q (y ⊗ₜ[R] q) = (q : M →ₗ[R] N) y := rfl

/-- An endomorphism in the span of the identity is a scalar, so it sends `y` into `R ∙ y`. -/
private lemma apply_mem_span_singleton_of_mem_span_one {f : Module.End R M}
    (hf : f ∈ (R ∙ (1 : Module.End R M))) (y : M) : f y ∈ (R ∙ y) := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hf
  exact Submodule.mem_span_singleton.mpr ⟨r, by rw [← hr]; simp⟩

end Eval

section Converse

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The finite generation criterion behind both converse implications: if the identity of `M` is a
value of a linear map `F : M ⊗[R] N →ₗ[R] (M → M)` whose value on a pure tensor `y ⊗ₜ b` is at
every point a multiple of `y`, then `M` is finitely generated, generated by the left-hand factors
of any representation of a preimage of the identity as a finite sum of pure tensors. -/
private lemma finite_of_apply_tmul_mem_span_singleton {N : Type*} [AddCommGroup N] [Module R N]
    (F : M ⊗[R] N →ₗ[R] (M → M)) (hF : ∀ (y : M) (b : N) (x : M), F (y ⊗ₜ[R] b) x ∈ (R ∙ y))
    (t : M ⊗[R] N) (ht : F t = id) : Module.Finite R M := by
  classical
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset t
  refine Module.finite_def.mpr ⟨s.image Prod.fst, eq_top_iff.mpr fun x _ => ?_⟩
  have hx : ∑ p ∈ s, F (p.1 ⊗ₜ[R] p.2) x = x := by
    rw [← Finset.sum_apply, ← map_sum, ← hs, ht, id_eq]
  refine hx ▸ Submodule.sum_mem _ fun p hp => Submodule.span_mono ?_ (hF p.1 p.2 x)
  exact Set.singleton_subset_iff.mpr (by simpa using Finset.mem_image_of_mem Prod.fst hp)

/-- Both converse implications of Stacks 059J: if `Q` carries a linear map `e : M ⊗[R] Q →ₗ[R] M`
sending `y ⊗ₜ q` into `R ∙ y` and having `y ↦ y ⊗ₜ q₀` as a section, then surjectivity of the
comparison map for the constant family `Q` indexed by `M` forces `M` to be finitely generated. -/
private lemma finite_of_surjective_piRightHom_const {Q : Type*} [AddCommGroup Q] [Module R Q]
    (e : M ⊗[R] Q →ₗ[R] M) (he : ∀ (y : M) (q : Q), e (y ⊗ₜ[R] q) ∈ (R ∙ y))
    (q₀ : Q) (hq₀ : ∀ y : M, e (y ⊗ₜ[R] q₀) = y)
    (h : Surjective (piRightHom R R M fun _ : M ↦ Q)) : Module.Finite R M := by
  obtain ⟨t, ht⟩ := h fun x => x ⊗ₜ[R] q₀
  refine finite_of_apply_tmul_mem_span_singleton (e.compLeft M ∘ₗ piRightHom R R M fun _ : M ↦ Q)
    (fun y b x => by simpa using he y (b x)) t (funext fun x => ?_)
  simpa [ht] using hq₀ x

/-- (3) ⇒ (1): item 3 tested on `R ∙ (1 : Module.End R M)`, the scalars as they act on `M`. Its
evaluation map sends `y ⊗ₜ q` into `R ∙ y` because an endomorphism in the span of the identity is
a scalar, and `y ⊗ₜ 1` to `y`. -/
private lemma finite_of_surjective_piRightHom_span_one
    (h : Surjective (piRightHom R R M fun _ : M ↦ (R ∙ (1 : Module.End R M)))) :
    Module.Finite R M :=
  finite_of_surjective_piRightHom_const (homEval _)
    (fun y q => by simpa [homEval_tmul] using apply_mem_span_singleton_of_mem_span_one q.2 y)
    ⟨1, Submodule.mem_span_singleton_self _⟩ (fun _ => by simp [homEval_tmul]) h

/-- (4) ⇒ (1): item 4 tested on `A = M`, through the identification of its map with the comparison
map for the constant family `R`, whose evaluation map `M ⊗[R] R → M` is `TensorProduct.rid`. -/
private lemma finite_of_surjective_piScalarRightHom
    (h : Surjective (piScalarRightHom R R M M)) : Module.Finite R M :=
  finite_of_surjective_piRightHom_const (TensorProduct.rid R M)
    (fun y r => Submodule.mem_span_singleton.mpr ⟨r, by simp⟩) 1 (fun _ => by simp)
    ((surjective_piScalarRightHom_iff M).mp h)

end Converse

-- The universe names are declared inside a section, so that they do not escape to importers.
section

/-- **Stacks 059J.** Let `R` be a commutative ring and `M` an `R`-module. The following are
equivalent: (1) `M` is finitely generated; (2) for every family `Q` of `R`-modules the canonical
map `M ⊗[R] (∀ α, Q α) → ∀ α, M ⊗[R] Q α` is surjective; (3) for every `R`-module `Q` and every
set `A` the canonical map `M ⊗[R] Q^A → (M ⊗[R] Q)^A` is surjective; (4) for every set `A` the
canonical map `M ⊗[R] R^A → M^A` is surjective. -/
@[stacks 059J]
public theorem _root_.Module.Finite.tfae_piRightHom_surjective (R : Type u) [CommRing R]
    (M : Type v)
    [AddCommGroup M] [Module R M] :
    List.TFAE
      [Module.Finite R M,
        ∀ (A : Type v) (Q : A → Type v) [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)],
          Function.Surjective (TensorProduct.piRightHom R R M Q),
        ∀ (A : Type v) (Q : Type v) [AddCommGroup Q] [Module R Q],
          Function.Surjective (TensorProduct.piRightHom R R M fun _ : A ↦ Q),
        ∀ A : Type v, Function.Surjective (TensorProduct.piScalarRightHom R R M A)] := by
  tfae_have 1 → 2 := fun _ A Q _ _ => surjective_piRightHom_of_finite Q
  tfae_have 2 → 3 := fun h A Q _ _ => h A fun _ => Q
  tfae_have 3 → 1 := fun h =>
    finite_of_surjective_piRightHom_span_one (h M (R ∙ (1 : Module.End R M)))
  tfae_have 1 → 4 := fun _ A =>
    (surjective_piScalarRightHom_iff A).mpr (surjective_piRightHom_of_finite _)
  tfae_have 4 → 1 := fun h => finite_of_surjective_piScalarRightHom (h M)
  tfae_finish

end

end DCAG.Module.FinitenessViaProducts

@[expose] public section

end
