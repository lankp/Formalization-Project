/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/UniversallyExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective

/-!
# Universally exact sequences

## Main definitions

* `UniversallyExact`: a short exact sequence `0 → M₁ → M₂ → M₃ → 0` that stays exact after every
  tensor product.

## Main results

* `UniversallyExact.flat_of_middle_flat`, `Module.flat_of_middle_flat_of_rTensor_injective`: if `M₂`
  is flat, then `M₁` and `M₃` are flat.

## References

* [Stacks Project, Tag 058I](https://stacks.math.columbia.edu/tag/058I)
* [Stacks Project, Tag 058P](https://stacks.math.columbia.edu/tag/058P)
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

variable {R : Type u} [CommRing R]

/-- A short exact sequence `0 → M₁ → M₂ → M₃ → 0` is *universally exact* if `M₁ → M₂` is universally
injective. -/
@[stacks 058I "universally exact"]
structure UniversallyExact
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (u : M₁ →ₗ[R] M₂) (v : M₂ →ₗ[R] M₃) : Prop where
  /-- The map `u` is injective. -/
  injective_u : Function.Injective u
  /-- The map `v` is surjective. -/
  surjective_v : Function.Surjective v
  /-- The sequence is exact at `M_2`: `range u = ker v`. -/
  exact : Function.Exact u v
  /-- The map `u` is universally injective (Definition 2). -/
  universally_injective_u : UniversallyInjective u

/-- A map of `R`-modules with injective base changes is injective. -/
theorem Module.injective_of_rTensor_injective {R : Type u} [CommRing R] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hf : ∀ (Q : Type max u v w) [AddCommGroup Q] [Module R Q],
      Function.Injective (f.rTensor Q)) :
    Function.Injective f := by
  intro a b hab
  let e : M ⊗[R] ULift.{max v w} R ≃ₗ[R] M :=
    LinearEquiv.lTensor M ULift.moduleEquiv ≪≫ₗ TensorProduct.rid R M
  have key : (a ⊗ₜ[R] ULift.up (1 : R) : M ⊗[R] ULift.{max v w} R)
      = b ⊗ₜ[R] ULift.up (1 : R) :=
    hf _ (by simp [hab])
  simpa [e] using congrArg e key

/-- Let `0 → M₁ → M₂ → M₃ → 0` be a short exact sequence with `M₂` flat and `M₁ → M₂` universally
injective. Then `M₁` and `M₃` are flat. -/
theorem Module.flat_of_middle_flat_of_rTensor_injective {R : Type u} [CommRing R] {M₁ : Type v}
    {M₂ : Type w} {M₃ : Type x} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Flat R M₂] (u : M₁ →ₗ[R] M₂) (v : M₂ →ₗ[R] M₃)
    (hv : Function.Surjective v) (huv : Function.Exact u v)
    (hu : ∀ (Q : Type max u v w x) [AddCommGroup Q] [Module R Q],
      Function.Injective (u.rTensor Q)) :
    Module.Flat R M₁ ∧ Module.Flat R M₃ := by
  have : Small.{max u v w x} R := ⟨⟨ULift.{max v w x} R, ⟨Equiv.ulift.symm⟩⟩⟩
  constructor <;> rw [Module.Flat.iff_lTensor_preserves_injective_linearMap'.{max u v w x}] <;>
    intro N N' _ _ _ _ g hg
  · refine Function.Injective.of_comp (f := u.rTensor N') ?_
    rw [← LinearMap.coe_comp, LinearMap.rTensor_comp_lTensor_comm u g,
      LinearMap.coe_comp]
    exact (Module.Flat.lTensor_preserves_injective_linearMap g hg).comp (hu N)
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective N hv x
    obtain ⟨z, hz⟩ := (rTensor_exact N' huv hv _).mp
      ((LinearMap.rTensor_lTensor_comm_apply v g y).trans hx)
    let π := (LinearMap.range g).mkQ
    have hgπ : Function.Exact g π := LinearMap.exact_map_mkQ_range g
    have h : u.rTensor (N' ⧸ LinearMap.range g) (π.lTensor M₁ z) = 0 := by
      rw [LinearMap.rTensor_lTensor_comm_apply, hz, ← LinearMap.lTensor_comp_apply,
        hgπ.linearMap_comp_eq_zero, LinearMap.lTensor_zero, LinearMap.zero_apply]
    obtain ⟨w, hw⟩ := (lTensor_exact M₁ hgπ (Submodule.mkQ_surjective _) _).mp
      (hu _ (h.trans (map_zero _).symm))
    have hy : g.lTensor M₂ y = g.lTensor M₂ (u.rTensor N w) := by
      rw [← hz, ← hw, LinearMap.rTensor_lTensor_comm_apply]
    rw [Module.Flat.lTensor_preserves_injective_linearMap g hg hy]
    exact (rTensor_exact N huv hv).apply_apply_eq_zero w

/-- Let `0 -> M_1 ->[u] M_2 ->[v] M_3 -> 0` be a universally exact sequence of `R`-modules with
`M_2` flat. Then `M_1` is flat and `M_3` is flat. See also [EGA, 0 6.7.4]. -/
@[stacks 058P]
theorem UniversallyExact.flat_of_middle_flat
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (u : M₁ →ₗ[R] M₂) (v : M₂ →ₗ[R] M₃)
    (hue : UniversallyExact u v) (hM₂ : Module.Flat R M₂) :
    Module.Flat R M₁ ∧ Module.Flat R M₃ := by
  exact Module.flat_of_middle_flat_of_rTensor_injective u v hue.surjective_v hue.exact
    hue.universally_injective_u
