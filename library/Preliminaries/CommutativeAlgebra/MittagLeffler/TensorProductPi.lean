/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/MittagLeffler/TensorProductPi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Module.Dominates
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Criteria
public import Preliminaries.CommutativeAlgebra.Module.FinitePresentation.TensorProductPi
public import Preliminaries.CommutativeAlgebra.Module.FinitePresentation.Factorization

/-!
# Mittag-Leffler modules and direct products

## Main results

* `Module.mittagLeffler_iff_piRightHom_injective`: `M` is Mittag-Leffler if and only if
  `M ⊗ ∏ Q α → ∏ (M ⊗ Q α)` is injective for every family `Q` of modules.

## References

* [Stacks Project, Tag 059M](https://stacks.math.columbia.edu/tag/059M)
-/

@[expose] public section

universe u v w t

namespace DCAG.MittagLeffler.TensorProductPi

open TensorProduct

variable {R : Type u} [CommRing R]

/-- Naturality of the comparison map `M ⊗ ∏ Q α → ∏ (M ⊗ Q α)` in the left tensor factor. -/
private lemma piRightHom_rTensor {M : Type v} {M' : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {A : Type t} (Q : A → Type*)
    [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)] (f : M →ₗ[R] M')
    (x : M ⊗[R] (∀ α, Q α)) (α : A) :
    TensorProduct.piRightHom R R M' Q (f.rTensor _ x) α
      = f.rTensor (Q α) (TensorProduct.piRightHom R R M Q x α) := by
  induction x using TensorProduct.inductionOn with
  | tmul m q => simp
  | add x y hx hy => simp [hx, hy]

/-- The comparison map of `M'` kills `f.rTensor X` iff `f ⊗ id` kills each component of the
comparison map of `M` at `X`. -/
private lemma piRightHom_rTensor_eq_zero_iff {M : Type v} {M' : Type w} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] {A : Type t} (Q : A → Type*)
    [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)] (f : M →ₗ[R] M') (X : M ⊗[R] (∀ α, Q α)) :
    TensorProduct.piRightHom R R M' Q (f.rTensor _ X) = 0 ↔
      ∀ α, f.rTensor (Q α) (TensorProduct.piRightHom R R M Q X α) = 0 := by
  simp [funext_iff, piRightHom_rTensor]

/-- Tensoring with a map on the left and with a map on the right commute. -/
private lemma rTensor_lTensor_apply {M M' N N' : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R N'] (f : M →ₗ[R] M') (e : N →ₗ[R] N') (z : M ⊗[R] N) :
    f.rTensor N' (LinearMap.lTensor M e z) = LinearMap.lTensor M' e (f.rTensor N z) := by
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor]

/-- Every element of `M ⊗[R] N` is the image of an element of `P ⊗[R] N` for some finitely
presented `R`-module `P` mapping to `M`: it is a finite sum of pure tensors, and a finite free
module on its left-hand factors will do. -/
private lemma exists_finitePresentation_rTensor_eq [Small.{v} R] {M : Type v} [AddCommGroup M]
    [Module R M] {N : Type w} [AddCommGroup N] [Module R N] (x : M ⊗[R] N) :
    ∃ (P : Type v) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.FinitePresentation R P)
      (g : P →ₗ[R] M) (y : P ⊗[R] N), g.rTensor N y = x := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset x
  set n := S.card
  set p : Fin n → M × N := fun i => (S.equivFin.symm i : M × N)
  set e := Shrink.linearEquiv R (Fin n → R)
  refine ⟨Shrink.{v} (Fin n → R), inferInstance, inferInstance,
    e.finitePresentation_iff.mpr inferInstance,
    Fintype.linearCombination R (fun i => (p i).1) ∘ₗ e.toLinearMap,
    ∑ i, e.symm (Pi.single i 1) ⊗ₜ[R] (p i).2, ?_⟩
  rw [hS]
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Fintype.linearCombination_apply_single,
    one_smul]
  rw [← Finset.sum_coe_sort S (fun q => (q.1 : M) ⊗ₜ[R] (q.2 : N))]
  exact Fintype.sum_equiv S.equivFin.symm _ _ fun i => rfl

/-- Stacks 059K in the form in which the argument uses it: for a finitely presented module the
comparison map `P ⊗ ∏ Q α → ∏ (P ⊗ Q α)` is bijective. -/
private lemma piRightHom_bijective (R : Type u) [CommRing R] [Small.{v} R] (P : Type v)
    [AddCommGroup P] [Module R P] [Module.FinitePresentation R P] (A : Type v) (Q : A → Type v)
    [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)] :
    Function.Bijective (TensorProduct.piRightHom R R P Q) := by
  have h : Module.FinitePresentation R P ↔
      ∀ (A : Type v) (Q : A → Type v) [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)],
        Function.Bijective (TensorProduct.piRightHom R R P Q) :=
    (Module.FinitePresentation.tfae_piRightHom_bijective R P).out 1 2
  exact h.mp inferInstance A Q

/-- The standard finitely presented `R`-module in the universe `v` with `n` generators and the
`m` relations `c`: a quotient of the `v`-small copy `Shrink (Fin n → R)` of `Rⁿ`. -/
private abbrev stdFP (R : Type u) [CommRing R] [Small.{v} R] {n m : ℕ}
    (c : Fin m → Shrink.{v} (Fin n → R)) : Type v :=
  Shrink.{v} (Fin n → R) ⧸ Submodule.span R (Set.range c)

/-- Every finitely presented `R`-module in the universe `v` is one of the standard ones. -/
private lemma exists_linearEquiv_stdFP (R : Type u) [CommRing R] [Small.{v} R] (Q : Type v)
    [AddCommGroup Q] [Module R Q] [Module.FinitePresentation R Q] :
    ∃ (n m : ℕ) (c : Fin m → Shrink.{v} (Fin n → R)), Nonempty (Q ≃ₗ[R] stdFP R c) := by
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin R Q
  set ε := (Shrink.linearEquiv.{v} R (Fin n → R)).symm
  obtain ⟨m, c, hc⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (hK.map (ε : (Fin n → R) →ₗ[R] Shrink.{v} (Fin n → R)))
  exact ⟨n, m, c, ⟨e.trans (Submodule.Quotient.equiv K _ ε hc.symm)⟩⟩

/-- The index type of the test family used in the proof that (2) implies (1): all pairs `(Q, x)`
with `Q` a standard finitely presented module and `x ∈ Ker(f ⊗ id_Q)`. -/
private abbrev relIndex {P M : Type v} [Small.{v} R] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] (f : P →ₗ[R] M) : Type v :=
  Σ (n m : ℕ) (c : Fin m → Shrink.{v} (Fin n → R)),
    ↥(LinearMap.ker (f.rTensor (stdFP R c)))

/-- The heart of the implication (2) ⟹ (1). Let `f : P → M` be a map from a finitely presented
module, let `(Q α)` be a family for which the comparison map of `M` is injective, and let
`(x α)` be a family of elements `x α ∈ Ker(f ⊗ id_{Q α})`. Then `f` factors through a finitely
presented module which kills every `x α`: the `x α` assemble to a single element of
`P ⊗ ∏ Q α`, the comparison map of `P` being bijective, that element dies in `M ⊗ ∏ Q α` by
injectivity, and Lemma 059L kills it at a finitely presented stage. -/
private lemma exists_factorization_forall_rTensor_eq_zero [Small.{v} R] {P M : Type v}
    [AddCommGroup P] [Module R P] [Module.FinitePresentation R P] [AddCommGroup M] [Module R M]
    {A : Type v} (Q : A → Type v) [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)]
    (hinj : Function.Injective (TensorProduct.piRightHom R R M Q)) (f : P →ₗ[R] M)
    (x : ∀ α, P ⊗[R] Q α) (hx : ∀ α, f.rTensor (Q α) (x α) = 0) :
    ∃ (P' : Type v) (_ : AddCommGroup P') (_ : Module R P')
      (_ : Module.FinitePresentation R P') (f' : P →ₗ[R] P') (g : P' →ₗ[R] M),
      f = g ∘ₗ f' ∧ ∀ α, f'.rTensor (Q α) (x α) = 0 := by
  obtain ⟨X, hX⟩ := (piRightHom_bijective R P A Q).surjective x
  have hMX : f.rTensor (∀ α, Q α) X = 0 := by
    refine hinj ?_
    rw [map_zero, piRightHom_rTensor_eq_zero_iff, hX]
    exact hx
  obtain ⟨P', _, _, _, f', g, hfg, hX'⟩ :=
    LinearMap.exists_finitePresentation_factorization_of_rTensor_apply_eq_zero f hMX
  refine ⟨P', inferInstance, inferInstance, inferInstance, f', g, hfg, fun α => ?_⟩
  have h0 := (piRightHom_rTensor_eq_zero_iff Q f' X).mp (by simp [hX'])
  rw [hX] at h0
  exact h0 α

/-- **Stacks 059M.** Let `R` be a commutative ring and `M` an `R`-module. Then `M` is
Mittag-Leffler — every map `f : P → M` from a finitely presented `R`-module dominates and is
dominated by a map `g : P → Q` into a finitely presented `R`-module, that is
`Ker(f ⊗ id_N) = Ker(g ⊗ id_N)` for every `R`-module `N`, which is condition (1) of
Proposition 059E — if and only if for every family `(Q α)` of `R`-modules the canonical map
`M ⊗[R] (∀ α, Q α) → ∀ α, M ⊗[R] Q α` is injective. -/
@[stacks 059M "Mittag-Leffler is spelled out inline as condition (1) of 059E; test data in the
universe of `M`, as in 059J and 059K, whence `Small.{v} R`."]
public theorem _root_.Module.mittagLeffler_iff_piRightHom_injective (R : Type u) [CommRing R]
    [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M] :
    (∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
        (f : P →ₗ[R] M), ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q)
          (_ : Module.FinitePresentation R Q) (g : P →ₗ[R] Q), ∀ (N : Type v) [AddCommGroup N]
            [Module R N], LinearMap.ker (f.rTensor N) = LinearMap.ker (g.rTensor N)) ↔
      ∀ (A : Type v) (Q : A → Type v) [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)],
        Function.Injective (TensorProduct.piRightHom R R M Q) := by
  constructor
  · intro H A Q _ _
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨P, _, _, _, g, y, rfl⟩ := exists_finitePresentation_rTensor_eq x
    obtain ⟨Q', _, _, _, h, hker⟩ := H P g
    have h0 : TensorProduct.piRightHom R R Q' Q (h.rTensor _ y) = 0 := by
      rw [piRightHom_rTensor_eq_zero_iff]
      intro α
      rw [← LinearMap.mem_ker, ← hker (Q α), LinearMap.mem_ker]
      exact (piRightHom_rTensor_eq_zero_iff Q g y).mp hx α
    have hy : y ∈ LinearMap.ker (h.rTensor (∀ α, Q α)) :=
      LinearMap.mem_ker.mpr ((piRightHom_bijective R Q' A Q).injective (by rw [h0, map_zero]))
    rwa [← hker (∀ α, Q α), LinearMap.mem_ker] at hy
  · intro H P _ _ _ f
    obtain ⟨P', _, _, _, f', g, hfg, key⟩ :=
      exists_factorization_forall_rTensor_eq_zero (fun α : relIndex f => stdFP R α.2.2.1)
        (H (relIndex f) _) f (fun α => (α.2.2.2 : P ⊗[R] stdFP R α.2.2.1)) fun α => α.2.2.2.2
    have hdom : f'.Dominates f := by
      rw [LinearMap.dominates_iff_forall_finitePresentation]
      intro Q _ _ _ z hz
      obtain ⟨n, m, c, ⟨e⟩⟩ := exists_linearEquiv_stdFP R Q
      have hz' : LinearMap.lTensor P (e : Q →ₗ[R] stdFP R c) z
          ∈ LinearMap.ker (f.rTensor (stdFP R c)) := by
        rw [LinearMap.mem_ker, rTensor_lTensor_apply, LinearMap.mem_ker.mp hz, map_zero]
      have h2 : LinearMap.lTensor P' (e : Q →ₗ[R] stdFP R c) (f'.rTensor Q z) = 0 := by
        rw [← rTensor_lTensor_apply]
        exact key ⟨n, m, c, ⟨_, hz'⟩⟩
      have hinj : Function.Injective (LinearMap.lTensor P' (e : Q →ₗ[R] stdFP R c)) :=
        (LinearEquiv.lTensor P' e).injective
      exact LinearMap.mem_ker.mpr (hinj (by simpa using h2))
    -- `f'.Dominates f` quantifies its test modules over `Type u`, that of `R`, while the test
    -- module `N` here lives in `Type v`; `ker_rTensor_le` is domination at a test module in any
    -- universe.
    refine ⟨P', inferInstance, inferInstance, inferInstance, f', fun N _ _ => le_antisymm
      (hdom.ker_rTensor_le N) fun z hz => ?_⟩
    rw [LinearMap.mem_ker, hfg, LinearMap.rTensor_comp, LinearMap.comp_apply,
      LinearMap.mem_ker.mp hz, map_zero]

end DCAG.MittagLeffler.TensorProductPi

@[expose] public section

end
