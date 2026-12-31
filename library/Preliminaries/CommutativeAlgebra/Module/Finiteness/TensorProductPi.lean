/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/Finiteness/TensorProductPi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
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

/-- If a finite family `x` generates `M`, then every element of `M ⊗ Q` has the form
`∑ i, x i ⊗ₜ q i`. -/
private lemma exists_fun_eq_sum_tmul {ι : Type*} [Fintype ι] {x : ι → M}
    (hx : Submodule.span R (Set.range x) = ⊤) (Q : Type*) [AddCommGroup Q] [Module R Q]
    (t : M ⊗[R] Q) : ∃ q : ι → Q, t = ∑ i, x i ⊗ₜ[R] q i := by
  induction t with
  | tmul y p =>
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
        (hx.ge (Submodule.mem_top : y ∈ ⊤))
      refine ⟨fun i ↦ c i • p, ?_⟩
      rw [← hc, sum_tmul]
      exact Finset.sum_congr rfl fun i _ ↦ smul_tmul _ _ _
  | add t₁ t₂ h₁ h₂ =>
      obtain ⟨q₁, rfl⟩ := h₁
      obtain ⟨q₂, rfl⟩ := h₂
      exact ⟨q₁ + q₂, by simp [tmul_add, Finset.sum_add_distrib]⟩

/-- For a finite module `M` the map `M ⊗ ∏ Q α → ∏ (M ⊗ Q α)` is surjective. -/
private lemma surjective_piRightHom_of_finite [Module.Finite R M] {A : Type*} (Q : A → Type*)
    [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)] : Surjective (piRightHom R R M Q) := by
  obtain ⟨n, x, hx⟩ := Module.Finite.exists_fin (R := R) (M := M)
  intro g
  choose q hq using fun α ↦ exists_fun_eq_sum_tmul hx (Q α) (g α)
  refine ⟨∑ i, x i ⊗ₜ[R] fun α ↦ q α i, funext fun α ↦ ?_⟩
  rw [map_sum, Finset.sum_apply]
  simpa using (hq α).symm

end Forward

section Scalar

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The map `M ⊗ R ^ A → M ^ A` is the map `M ⊗ R ^ A → (M ⊗ R) ^ A` followed by `M ⊗ R ≃ M`. -/
private lemma piScalarRightHom_eq_comp_piRightHom (A : Type*) :
    piScalarRightHom R R M A =
      (LinearEquiv.piCongrRight fun _ : A ↦ TensorProduct.rid R M).toLinearMap ∘ₗ
        piRightHom R R M fun _ : A ↦ R :=
  TensorProduct.ext' fun y r ↦ funext fun _ ↦ by simp

/-- The map `M ⊗ R ^ A → M ^ A` is surjective if and only if `M ⊗ R ^ A → (M ⊗ R) ^ A` is. -/
private lemma surjective_piScalarRightHom_iff (A : Type*) :
    Surjective (piScalarRightHom R R M A) ↔ Surjective (piRightHom R R M fun _ : A ↦ R) := by
  rw [piScalarRightHom_eq_comp_piRightHom]
  exact (LinearEquiv.piCongrRight fun _ : A ↦ TensorProduct.rid R M).toEquiv.comp_surjective _

end Scalar

section Eval

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- The evaluation `M ⊗ Q → N` for a module `Q` of linear maps `M → N`. -/
@[sga "5 IIIB 5.0" "special case"]
private noncomputable def homEval (Q : Submodule R (M →ₗ[R] N)) : M ⊗[R] Q →ₗ[R] N :=
  TensorProduct.lift (LinearMap.applyₗ.compl₂ Q.subtype)

private lemma homEval_tmul (Q : Submodule R (M →ₗ[R] N)) (y : M) (q : Q) :
    homEval Q (y ⊗ₜ[R] q) = (q : M →ₗ[R] N) y := rfl

/-- A multiple of the identity maps `y` to a multiple of `y`. -/
private lemma apply_mem_span_singleton_of_mem_span_one {f : Module.End R M}
    (hf : f ∈ (R ∙ (1 : Module.End R M))) (y : M) : f y ∈ (R ∙ y) := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hf
  exact Submodule.mem_span_singleton.mpr ⟨r, by rw [← hr]; simp⟩

end Eval

section Converse

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Let `F : M ⊗ N → (M → M)` be a linear map such that all values of `F (y ⊗ₜ b)` are multiples of
`y`. If the identity is in the image of `F`, then `M` is finite. -/
private lemma finite_of_apply_tmul_mem_span_singleton {N : Type*} [AddCommGroup N] [Module R N]
    (F : M ⊗[R] N →ₗ[R] (M → M)) (hF : ∀ (y : M) (b : N) (x : M), F (y ⊗ₜ[R] b) x ∈ (R ∙ y))
    (t : M ⊗[R] N) (ht : F t = id) : Module.Finite R M := by
  classical
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset t
  refine Module.finite_def.mpr ⟨s.image Prod.fst, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx : ∑ p ∈ s, F (p.1 ⊗ₜ[R] p.2) x = x := by
    rw [← Finset.sum_apply, ← map_sum, ← hs, ht, id_eq]
  refine hx ▸ Submodule.sum_mem _ fun p hp ↦ Submodule.span_mono ?_ (hF p.1 p.2 x)
  exact Set.singleton_subset_iff.mpr (by simpa using Finset.mem_image_of_mem Prod.fst hp)

/-- Let `e : M ⊗ Q → M` be a linear map such that `e (y ⊗ₜ q)` is a multiple of `y` and
`e (y ⊗ₜ q₀) = y`. If `M ⊗ Q ^ M → (M ⊗ Q) ^ M` is surjective, then `M` is finite. -/
private lemma finite_of_surjective_piRightHom_const {Q : Type*} [AddCommGroup Q] [Module R Q]
    (e : M ⊗[R] Q →ₗ[R] M) (he : ∀ (y : M) (q : Q), e (y ⊗ₜ[R] q) ∈ (R ∙ y))
    (q₀ : Q) (hq₀ : ∀ y : M, e (y ⊗ₜ[R] q₀) = y)
    (h : Surjective (piRightHom R R M fun _ : M ↦ Q)) : Module.Finite R M := by
  obtain ⟨t, ht⟩ := h fun x ↦ x ⊗ₜ[R] q₀
  refine finite_of_apply_tmul_mem_span_singleton (e.compLeft M ∘ₗ piRightHom R R M fun _ : M ↦ Q)
    (fun y b x ↦ by simpa using he y (b x)) t (funext fun x ↦ ?_)
  simpa [ht] using hq₀ x

/-- Let `Q` be the module of multiples of the identity of `M`. If `M ⊗ Q ^ M → (M ⊗ Q) ^ M` is
surjective, then `M` is finite. -/
private lemma finite_of_surjective_piRightHom_span_one
    (h : Surjective (piRightHom R R M fun _ : M ↦ (R ∙ (1 : Module.End R M)))) :
    Module.Finite R M :=
  finite_of_surjective_piRightHom_const (homEval _)
    (fun y q ↦ by simpa [homEval_tmul] using apply_mem_span_singleton_of_mem_span_one q.2 y)
    ⟨1, Submodule.mem_span_singleton_self _⟩ (fun _ ↦ by simp [homEval_tmul]) h

/-- If `M ⊗ R ^ M → M ^ M` is surjective, then `M` is finite. -/
private lemma finite_of_surjective_piScalarRightHom
    (h : Surjective (piScalarRightHom R R M M)) : Module.Finite R M :=
  finite_of_surjective_piRightHom_const (TensorProduct.rid R M)
    (fun y r ↦ Submodule.mem_span_singleton.mpr ⟨r, by simp⟩) 1 (fun _ ↦ by simp)
    ((surjective_piScalarRightHom_iff M).mp h)

end Converse

/-- **Stacks 059J.** The following are equivalent for a module `M`:

1. `M` is finite;
2. `M ⊗ ∏ Q α → ∏ (M ⊗ Q α)` is surjective for every family `Q` of modules;
3. `M ⊗ Q ^ A → (M ⊗ Q) ^ A` is surjective for every module `Q` and every set `A`;
4. `M ⊗ R ^ A → M ^ A` is surjective for every set `A`. -/
@[stacks 059J]
theorem _root_.Module.Finite.tfae_piRightHom_surjective (R : Type u) [CommRing R]
    (M : Type v)
    [AddCommGroup M] [Module R M] :
    List.TFAE
      [Module.Finite R M,
        ∀ (A : Type v) (Q : A → Type v) [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)],
          Function.Surjective (TensorProduct.piRightHom R R M Q),
        ∀ (A : Type v) (Q : Type v) [AddCommGroup Q] [Module R Q],
          Function.Surjective (TensorProduct.piRightHom R R M fun _ : A ↦ Q),
        ∀ A : Type v, Function.Surjective (TensorProduct.piScalarRightHom R R M A)] := by
  tfae_have 1 → 2 := fun _ A Q _ _ ↦ surjective_piRightHom_of_finite Q
  tfae_have 2 → 3 := fun h A Q _ _ ↦ h A fun _ ↦ Q
  tfae_have 3 → 1 := fun h ↦
    finite_of_surjective_piRightHom_span_one (h M (R ∙ (1 : Module.End R M)))
  tfae_have 1 → 4 := fun _ A ↦
    (surjective_piScalarRightHom_iff A).mpr (surjective_piRightHom_of_finite _)
  tfae_have 4 → 1 := fun h ↦ finite_of_surjective_piScalarRightHom (h M)
  tfae_finish

end DCAG.Module.FinitenessViaProducts
