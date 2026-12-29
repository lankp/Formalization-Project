/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/UniversallyExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.Tags.StacksAttribute

/-!
# Universally exact sequences

## Main definitions

* `UniversallyExact`: a short exact sequence `0 → M₁ → M₂ → M₃ → 0` that stays exact after every
  tensor product.

## Main results

* `UniversallyExact.flat_of_middle_flat`: if `M₂` is flat, then `M₁` and `M₃` are flat.

## References

* [Stacks Project, Tag 058I](https://stacks.math.columbia.edu/tag/058I)
* [Stacks Project, Tag 058P](https://stacks.math.columbia.edu/tag/058P)
-/

@[expose] public section
universe u v

variable {R : Type u} [CommRing R]

-- ===== merged from DCAG.Ch10.Sec82.Tag058P =====

@[expose] public section
-- We work in a fixed universe `u`, over a fixed commutative ring `R : Type u`, with all
-- modules and the test module `Q` living in `Type u`. Flatness and universal injectivity
-- are robust under change of universe, so this is faithful to the (universe-agnostic)
-- mathematical statement.

variable {R : Type u} [CommRing R]

/--
The short exact sequence `0 -> M_1 ->[u] M_2 ->[v] M_3 -> 0` is *universally exact* if it
is a short exact sequence (`u` injective, `v` surjective, exact at `M_2`) and the map `u`
is universally injective. This is the second of the two notions of Stacks 058I; the first,
universally injective maps, is `UniversallyInjective`. -/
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

/-- `rTensor` and `lTensor` commute (naturality of the tensor product in both variables). -/
private theorem rTensor_comp_lTensor_comm {M M' N N' : Type u} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup N] [AddCommGroup N'] [Module R M] [Module R M'] [Module R N] [Module R N']
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') :
    f.rTensor N' ∘ₗ g.lTensor M = g.lTensor M' ∘ₗ f.rTensor N := by
  rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

/-- **Theorem (Stacks Tag 058P, Lemma 10.82.7).**
Let `0 -> M_1 ->[u] M_2 ->[v] M_3 -> 0` be a universally exact sequence of `R`-modules
with `M_2` flat. Then `M_1` is flat and `M_3` is flat. -/
@[stacks 058P, ega "0 6.7.4" "partial"]
theorem UniversallyExact.flat_of_middle_flat
    {M₁ M₂ M₃ : Type u} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module R M₁] [Module R M₂] [Module R M₃]
    (u : M₁ →ₗ[R] M₂) (v : M₂ →ₗ[R] M₃)
    (hue : UniversallyExact u v) (hM₂ : Module.Flat R M₂) :
    Module.Flat R M₁ ∧ Module.Flat R M₃ := by
  have hM₁ : Module.Flat R M₁ := by
    rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
    intro N N' _ _ _ _ g hg
    refine Function.Injective.of_comp (f := LinearMap.rTensor N' u) ?_
    rw [← LinearMap.coe_comp, rTensor_comp_lTensor_comm u g, LinearMap.coe_comp]
    exact (Module.Flat.lTensor_preserves_injective_linearMap g hg).comp
      (hue.universally_injective_u N)
  refine ⟨hM₁, ?_⟩
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ g hg
  set Qm : Submodule R N' := LinearMap.range g
  set π : N' →ₗ[R] (N' ⧸ Qm) := Qm.mkQ
  have hgπ : Function.Exact g π := LinearMap.exact_map_mkQ_range g
  have hπg : π ∘ₗ g = 0 := by
    ext x
    simpa using (hgπ.apply_apply_eq_zero x)
  have hrowN' : Function.Exact (LinearMap.rTensor N' u) (LinearMap.rTensor N' v) :=
    rTensor_exact N' hue.exact hue.surjective_v
  have hcolM₁ : Function.Exact (LinearMap.lTensor M₁ g) (LinearMap.lTensor M₁ π) :=
    lTensor_exact M₁ hgπ Qm.mkQ_surjective
  rw [injective_iff_map_eq_zero (LinearMap.lTensor M₃ g)]
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective N hue.surjective_v x
  have h1 : (LinearMap.rTensor N' v) ((LinearMap.lTensor M₂ g) y) = 0 :=
    (LinearMap.congr_fun (rTensor_comp_lTensor_comm v g) y).trans hx
  rw [hrowN'] at h1
  obtain ⟨z, hz⟩ := h1
  have h2 : (LinearMap.rTensor (N' ⧸ Qm) u) ((LinearMap.lTensor M₁ π) z) = 0 := by
    have e := LinearMap.congr_fun (rTensor_comp_lTensor_comm u π) z
    simp only [LinearMap.comp_apply] at e
    rw [e, hz, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hπg]
    simp
  have h3 : (LinearMap.lTensor M₁ π) z = 0 := hue.universally_injective_u (N' ⧸ Qm) h2
  rw [hcolM₁] at h3
  obtain ⟨w, hw⟩ := h3
  have h4 : (LinearMap.lTensor M₂ g) y = (LinearMap.lTensor M₂ g) ((LinearMap.rTensor N u) w) := by
    rw [← hz, ← hw]
    exact LinearMap.congr_fun (rTensor_comp_lTensor_comm u g) w
  rw [Module.Flat.lTensor_preserves_injective_linearMap g hg h4]
  exact (rTensor_exact N hue.exact hue.surjective_v).apply_apply_eq_zero w
