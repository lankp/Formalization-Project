/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/FinitePresentation/Factorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Module.StablyFree.Basic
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
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TensorProduct.DirectLimitFG
public import Mathlib.RingTheory.TotallySplit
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
public import Preliminaries.CommutativeAlgebra.Module.Factorization

/-!
# Factorization through a finitely presented module

## Main results

* `LinearMap.exists_finitePresentation_factorization_of_rTensor_apply_eq_zero`: let `f : P → M` be a
  map from a finitely presented module and `x ∈ P ⊗ Q` an element that `f ⊗ Q` kills. Then `f`
  factors through a map from `P` to a finitely presented module that already kills `x`.

## References

* [Stacks Project, Tag 059L](https://stacks.math.columbia.edu/tag/059L)
-/

@[expose] public section

universe u v w t

namespace DCAG.FinitePresentation.Factorization

open TensorProduct LinearMap

section Helpers

variable {R : Type u} [CommRing R] {Q : Type w} [AddCommGroup Q] [Module R Q]

/-- For submodules `A ≤ B` of `F` the image of `A ⊗ Q` in `F ⊗ Q` is contained in that of
`B ⊗ Q`. -/
private lemma range_rTensor_subtype_mono {F : Type*} [AddCommGroup F] [Module R F]
    {A B : Submodule R F} (h : A ≤ B) :
    range (A.subtype.rTensor Q) ≤ range (B.subtype.rTensor Q) := by
  rw [show A.subtype = B.subtype ∘ₗ Submodule.inclusion h from rfl, rTensor_comp]
  exact range_comp_le_range _ _

/-- An element of `F ⊗ Q` in the image of `K ⊗ Q` lies in the image of `K₀ ⊗ Q` for a finitely
generated `K₀ ≤ K`. -/
private lemma exists_fg_le_of_mem_range_rTensor_subtype {F : Type*} [AddCommGroup F] [Module R F]
    (K : Submodule R F) {v : F ⊗[R] Q} (hv : v ∈ range (K.subtype.rTensor Q)) :
    ∃ K₀ ≤ K, K₀.FG ∧ v ∈ range (K₀.subtype.rTensor Q) := by
  obtain ⟨w, rfl⟩ := hv
  obtain ⟨K', hK', hw⟩ :=
    TensorProduct.exists_finite_submodule_left_of_setFinite {w} (Set.finite_singleton w)
  obtain ⟨w', hw'⟩ := hw rfl
  refine ⟨range (K.subtype ∘ₗ K'.subtype), ?_, ?_, ?_⟩
  · exact (range_comp_le_range _ _).trans_eq K.range_subtype
  · rw [range_comp, Submodule.range_subtype]
    exact (Module.Finite.iff_fg.mp hK').map _
  · rw [← rTensor_range]
    exact ⟨w', by rw [rTensor_comp, comp_apply, hw']⟩

/-- Let `M₁` be a finitely generated submodule of `M`. An element of `M₁ ⊗ Q` that vanishes in
`M ⊗ Q` vanishes in `M₂ ⊗ Q` for a finitely generated `M₂ ≥ M₁`. -/
private lemma exists_fg_ge_of_rTensor_subtype_eq_zero {M : Type v} [AddCommGroup M] [Module R M]
    {M₁ : Submodule R M} (h₁ : M₁.FG) (v : M₁ ⊗[R] Q)
    (hv : M₁.subtype.rTensor Q v = 0) :
    ∃ (M₂ : Submodule R M) (h : M₁ ≤ M₂), M₂.FG ∧ (Submodule.inclusion h).rTensor Q v = 0 := by
  classical
  have : IsDirectedOrder {N : Submodule R M // N.FG} :=
    ⟨fun A B ↦ ⟨⟨A.1 ⊔ B.1, A.2.sup B.2⟩, le_sup_left, le_sup_right⟩⟩
  have := Submodule.FG.rTensor.directedSystem R M Q
  have key : Module.DirectLimit.of R {N : Submodule R M // N.FG} (fun N ↦ N.val ⊗[R] Q)
      (fun ⦃_ _⦄ h ↦ (Submodule.inclusion h).rTensor Q) ⟨M₁, h₁⟩ v = 0 := by
    apply (Submodule.FG.rTensor.directLimit R M Q).injective
    rw [Submodule.FG.rTensor.directLimit_apply' R M Q h₁ v, hv, map_zero]
  obtain ⟨⟨M₂, h₂⟩, hle, hzero⟩ := Module.DirectLimit.of.zero_exact key
  exact ⟨M₂, hle, h₂, hzero⟩

/-- Let `f : P → M` be a map from a finite module and `x ∈ P ⊗ Q` an element that `f ⊗ Q` kills.
Then `f` factors through a finitely generated submodule `M₂` of `M` such that `P → M₂` already kills
`x`. -/
private lemma exists_fg_factorization_rTensor_eq_zero {P M : Type v} [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] [Module.Finite R P] (f : P →ₗ[R] M) {x : P ⊗[R] Q}
    (hx : f.rTensor Q x = 0) :
    ∃ (M₂ : Submodule R M) (_ : M₂.FG) (f₀ : P →ₗ[R] M₂),
      M₂.subtype ∘ₗ f₀ = f ∧ f₀.rTensor Q x = 0 := by
  have h₁ : (range f).FG := by
    rw [range_eq_map]
    exact (Module.Finite.iff_fg.mp inferInstance).map f
  have hv : (range f).subtype.rTensor Q (f.rangeRestrict.rTensor Q x) = 0 := by
    rw [← rTensor_comp_apply, show (range f).subtype ∘ₗ f.rangeRestrict = f from rfl, hx]
  obtain ⟨M₂, hle, h₂, hzero⟩ :=
    exists_fg_ge_of_rTensor_subtype_eq_zero h₁ (f.rangeRestrict.rTensor Q x) hv
  refine ⟨M₂, h₂, Submodule.inclusion hle ∘ₗ f.rangeRestrict, rfl, ?_⟩
  rw [rTensor_comp_apply, hzero]

/-- Let `f : P → M` be a map from a finitely presented to a finite module and `x ∈ P ⊗ Q` an element
that `f ⊗ Q` kills. Then `f` factors through a quotient of `R ^ k` by a finitely generated submodule
`K` such that `P → R ^ k ⧸ K` already kills `x`. -/
private lemma exists_quotient_factorization_rTensor_eq_zero {P : Type v} {M : Type*}
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [Module.FinitePresentation R P]
    [Module.Finite R M] (f : P →ₗ[R] M) {x : P ⊗[R] Q} (hx : f.rTensor Q x = 0) :
    ∃ (k : ℕ) (K : Submodule R (Fin k → R)) (_ : K.FG) (f' : P →ₗ[R] (Fin k → R) ⧸ K)
      (g : ((Fin k → R) ⧸ K) →ₗ[R] M), f = g ∘ₗ f' ∧ f'.rTensor Q x = 0 := by
  obtain ⟨n, _, p, _, hp, hq⟩ := Module.FinitePresentation.exists_fin' R P
  have hpK : (ker p).FG := by
    rw [hq.linearMap_ker_eq, range_eq_map]
    exact Module.Finite.fg_top.map _
  obtain ⟨k, σ, hσ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨u, hu⟩ := Module.projective_lifting_property σ (f ∘ₗ p) hσ
  obtain ⟨z, rfl⟩ := rTensor_surjective Q hp x
  have hz : u.rTensor Q z ∈ range ((ker σ).subtype.rTensor Q) := by
    rw [← (rTensor_exact Q (exact_subtype_ker_map σ) hσ).linearMap_ker_eq, mem_ker,
      ← rTensor_comp_apply, hu, rTensor_comp_apply, hx]
  obtain ⟨K₀, hK₀, hfg, hzK₀⟩ := exists_fg_le_of_mem_range_rTensor_subtype _ hz
  let K := K₀ ⊔ (ker p).map u
  have hK : K ≤ ker σ := sup_le hK₀ (Submodule.map_le_iff_le_comap.2 fun y hy ↦ by
    simp [← comp_apply, hu, mem_ker.1 hy])
  obtain ⟨f', hf'⟩ := exists_comp_eq_of_ker_le hp (g := K.mkQ ∘ₗ u) fun y hy ↦ by
    simpa using (le_sup_right : _ ≤ K) (Submodule.mem_map_of_mem hy)
  refine ⟨k, K, hfg.sup (hpK.map u), f', K.liftQ σ hK, ?_, ?_⟩
  · rw [← cancel_right hp, comp_assoc, hf', ← comp_assoc, Submodule.liftQ_mkQ, hu]
  · rw [← rTensor_comp_apply, hf', rTensor_comp_apply, ← mem_ker, rTensor_mkQ]
    exact range_rTensor_subtype_mono le_sup_left hzK₀

/-- A factorization through a small finitely presented module gives one through a finitely presented
module in the universe of `P` and `M`. -/
private lemma exists_shrink_factorization {P M : Type v} {P'' : Type t} [AddCommGroup P]
    [Module R P] [AddCommGroup M] [Module R M] [AddCommGroup P''] [Module R P'']
    [Module.FinitePresentation R P''] [Small.{v} P''] {f : P →ₗ[R] M} {x : P ⊗[R] Q}
    (f' : P →ₗ[R] P'') (g : P'' →ₗ[R] M) (hfg : f = g ∘ₗ f') (hx : f'.rTensor Q x = 0) :
    ∃ (P' : Type v) (_ : AddCommGroup P') (_ : Module R P')
      (_ : Module.FinitePresentation R P') (f' : P →ₗ[R] P') (g : P' →ₗ[R] M),
      f = g ∘ₗ f' ∧ f'.rTensor Q x = 0 := by
  refine ⟨Shrink.{v} P'', inferInstance, inferInstance,
    Module.FinitePresentation.of_equiv (Shrink.linearEquiv R P'').symm,
    (Shrink.linearEquiv R P'').symm ∘ₗ f', g ∘ₗ (Shrink.linearEquiv R P'' : _ →ₗ[R] _), ?_, ?_⟩
  · rw [hfg]
    ext y
    simp
  · rw [rTensor_comp_apply, hx, map_zero]

end Helpers

/-- **Stacks 059L.** Let `f : P → M` be a map from a finitely presented module and `x ∈ P ⊗ Q` an
element that `f ⊗ Q` kills. Then `f` is the composite of maps `f' : P → P'` and `P' → M`, with `P'`
finitely presented, such that `f' ⊗ Q` kills `x`. -/
@[stacks 059L]
theorem _root_.LinearMap.exists_finitePresentation_factorization_of_rTensor_apply_eq_zero
    {R : Type u} [CommRing R] [Small.{v} R] {P M : Type v} {Q : Type w} [AddCommGroup P]
    [Module R P] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    [Module.FinitePresentation R P] (f : P →ₗ[R] M) {x : P ⊗[R] Q}
    (hx : f.rTensor Q x = 0) :
    ∃ (P' : Type v) (_ : AddCommGroup P') (_ : Module R P')
      (_ : Module.FinitePresentation R P') (f' : P →ₗ[R] P') (g : P' →ₗ[R] M),
      f = g ∘ₗ f' ∧ f'.rTensor Q x = 0 := by
  obtain ⟨M₂, h₂, f₀, hf₀, hx₀⟩ := exists_fg_factorization_rTensor_eq_zero f hx
  have : Module.Finite R M₂ := Module.Finite.iff_fg.mpr h₂
  obtain ⟨k, K, hK, f', g, hfg, hx'⟩ := exists_quotient_factorization_rTensor_eq_zero f₀ hx₀
  have : Module.FinitePresentation R ((Fin k → R) ⧸ K) :=
    Module.finitePresentation_of_free_of_surjective K.mkQ K.mkQ_surjective
      (by rwa [Submodule.ker_mkQ])
  have : Small.{v} ((Fin k → R) ⧸ K) := small_of_surjective K.mkQ_surjective
  refine exists_shrink_factorization f' (M₂.subtype ∘ₗ g) ?_ hx'
  rw [← hf₀, hfg, comp_assoc]

end DCAG.FinitePresentation.Factorization
