/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Module/FinitePresentation/Factorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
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

/-- Tensoring the inclusion of submodules `A ≤ B` with `Q` is monotone on ranges. -/
private lemma range_rTensor_subtype_mono {F : Type*} [AddCommGroup F] [Module R F]
    {A B : Submodule R F} (h : A ≤ B) :
    range (A.subtype.rTensor Q) ≤ range (B.subtype.rTensor Q) := by
  rw [show A.subtype = B.subtype ∘ₗ Submodule.inclusion h from rfl, rTensor_comp]
  exact range_comp_le_range _ _

/-- An element of `F ⊗ Q` in the image of `K ⊗ Q` is in the image of `K₀ ⊗ Q` for some finitely
generated `K₀ ≤ K`: only finitely many elements of `K` are involved in it. -/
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

/-- **The colimit step.** An element of `M₁ ⊗ Q`, for `M₁` a finitely generated submodule of `M`,
which is killed in `M ⊗ Q` is already killed in `M₂ ⊗ Q` for some finitely generated
`M₂` with `M₁ ≤ M₂`: this is the statement that `M ⊗ Q` is the direct limit of the `M' ⊗ Q`
over the finitely generated submodules `M'` of `M`. -/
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

/-- **Shrinking the target.** A map `f : P → M` out of a finitely generated module factors
through a finitely generated submodule `M₂` of `M`, and `M₂` can be chosen so that an element of
`P ⊗ Q` killed by `f ⊗ id_Q` is killed by the corestriction of `f` to `M₂` tensored with `Q`. -/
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

/-- **The construction.** A map from a finitely presented module to a finitely generated module
factors through an explicit finite presentation `(Fin k → R) ⧸ K` in which a prescribed element of
the kernel of `f ⊗ id_Q` is killed. -/
private lemma exists_quotient_factorization_rTensor_eq_zero {P : Type v} {M : Type*}
    [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M] [Module.FinitePresentation R P]
    [Module.Finite R M] (f : P →ₗ[R] M) {x : P ⊗[R] Q} (hx : f.rTensor Q x = 0) :
    ∃ (k : ℕ) (K : Submodule R (Fin k → R)) (_ : K.FG) (f' : P →ₗ[R] (Fin k → R) ⧸ K)
      (g : ((Fin k → R) ⧸ K) →ₗ[R] M), f = g ∘ₗ f' ∧ f'.rTensor Q x = 0 := by
  classical
  -- a presentation `R^n / KP ≃ P` of `P`, with `KP` finitely generated
  obtain ⟨n, KP, e, hKP⟩ := Module.FinitePresentation.exists_fin R P
  set p : (Fin n → R) →ₗ[R] P := e.symm ∘ₗ KP.mkQ with hp
  have hpsurj : Function.Surjective p := e.symm.surjective.comp KP.mkQ_surjective
  -- a presentation `R^k ↠ M` of `M`, and a lift `u` of `f ∘ p` along it
  obtain ⟨k, σ, hσ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨u, hu⟩ := Module.projective_lifting_property σ (f ∘ₗ p) hσ
  obtain ⟨z, hz⟩ := rTensor_surjective Q hpsurj x
  -- the relations of `P` land in `ker σ`
  have hrel : KP.map u ≤ ker σ := by
    rw [Submodule.map_le_iff_le_comap]
    intro y hy
    have hy' : p y = 0 := by
      rw [hp]
      simp [(Submodule.Quotient.mk_eq_zero _).2 hy]
    simp [← comp_apply, hu, hy']
  -- the lift of `x` is killed in `M ⊗ Q`, hence comes from `ker σ ⊗ Q`
  have hmem : u.rTensor Q z ∈ range ((ker σ).subtype.rTensor Q) := by
    rw [← (rTensor_exact Q (exact_subtype_ker_map σ) hσ).linearMap_ker_eq]
    rw [mem_ker, ← rTensor_comp_apply, hu, rTensor_comp_apply, hz, hx]
  obtain ⟨K₀, hK₀le, hK₀fg, hK₀mem⟩ := exists_fg_le_of_mem_range_rTensor_subtype _ hmem
  -- the finite presentation: relations of `P` together with the witness of the vanishing
  refine ⟨k, K₀ ⊔ KP.map u, hK₀fg.sup (hKP.map u), ?_⟩
  have hmem₁ : ∀ y ∈ KP, u y ∈ K₀ ⊔ KP.map u := fun y hy ↦
    Submodule.mem_sup_right (Submodule.mem_map_of_mem hy)
  set K₁ := K₀ ⊔ KP.map u
  have hK₁le : K₁ ≤ ker σ := sup_le hK₀le hrel
  have hdesc : KP ≤ ker (K₁.mkQ ∘ₗ u) := fun y hy ↦ by
    simpa using hmem₁ y hy
  have hf'p : (KP.liftQ (K₁.mkQ ∘ₗ u) hdesc ∘ₗ e.toLinearMap) ∘ₗ p = K₁.mkQ ∘ₗ u := by
    rw [hp]
    ext y
    simp
  refine ⟨KP.liftQ (K₁.mkQ ∘ₗ u) hdesc ∘ₗ e.toLinearMap,
    K₁.liftQ σ (fun y hy ↦ hK₁le hy), ?_, ?_⟩
  · have hmaps : (K₁.liftQ σ (fun y hy ↦ hK₁le hy) ∘ₗ
        (KP.liftQ (K₁.mkQ ∘ₗ u) hdesc ∘ₗ e.toLinearMap)) ∘ₗ p = f ∘ₗ p := by
      rw [comp_assoc, hf'p, ← comp_assoc, Submodule.liftQ_mkQ, hu]
    ext y
    obtain ⟨y, rfl⟩ := hpsurj y
    simpa using (congr($hmaps y)).symm
  · rw [← hz, ← rTensor_comp_apply, hf'p, rTensor_comp_apply, ← mem_ker, rTensor_mkQ]
    exact range_rTensor_subtype_mono le_sup_left hK₀mem

/-- **The universe step.** A factorization through a finitely presented module in any universe
gives one through a finitely presented module in the universe of `P` and `M`, as soon as the
former is small. -/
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

/-- **Stacks 059L.** Let `R` be a commutative ring, `P` a finitely presented `R`-module,
`f : P → M` a map of `R`-modules and `Q` an `R`-module, and let `x ∈ P ⊗ Q` be killed by
`f ⊗ id_Q`. Then there are a finitely presented `R`-module `P'` and maps `f' : P → P'`,
`g : P' → M` with `f = g ∘ f'` such that `x` is killed by `f' ⊗ id_Q`. -/
@[stacks 059L "The kernel conditions are elementwise, `x` being a single element; `f` factors
through `f'` by the pinned equation `f = g ∘ₗ f'`."]
public theorem _root_.LinearMap.exists_finitePresentation_factorization_of_rTensor_apply_eq_zero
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

open TensorProduct

@[expose] public section

end
