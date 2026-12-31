/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/DirectLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# Flatness and directed colimits

Let `R` be the colimit of a directed system of commutative rings `R_i`.

1. An `R`-module that is flat over every `R_i` is flat over `R`.
2. The colimit of a compatible system of flat `R_i`-modules `M_i` is flat over `R`.

## Main results

* `DCAG.ColimitRingsFlat.flat_directLimit`, `directLimit_flat`, `Module.Flat.directLimit`: over a
  fixed ring, a directed colimit of flat modules is flat.
* `directLimit_map_injective`: a directed colimit of injective maps is injective.

A directed colimit of faithfully flat algebras is faithfully flat.

## References

* [Stacks Project, Tag 05UT](https://stacks.math.columbia.edu/tag/05UT)
-/

@[expose] public section

namespace DCAG.ColimitRingsFlat

/-! ### A directed colimit of flat modules over a fixed ring -/

/-- If `g i : G i →ₗ[R] G' i` are injective and commute with the transition maps of two
directed systems (the target system being a `DirectedSystem`), then the induced map
`Module.DirectLimit.map g hg` on the colimits is injective. -/
private theorem flat_directLimit.map_inj_aux
    {R : Type*} [Semiring R] {ι : Type*} [Preorder ι] [DecidableEq ι] [Nonempty ι]
    [IsDirectedOrder ι]
    {G : ι → Type*} [(i : ι) → AddCommMonoid (G i)] [(i : ι) → Module R (G i)]
    {f : (i j : ι) → i ≤ j → G i →ₗ[R] G j}
    {G' : ι → Type*} [(i : ι) → AddCommMonoid (G' i)] [(i : ι) → Module R (G' i)]
    {f' : (i j : ι) → i ≤ j → G' i →ₗ[R] G' j}
    [DirectedSystem G' (fun i j h ↦ (f' i j h : G' i → G' j))]
    (g : (i : ι) → G i →ₗ[R] G' i)
    (hg : ∀ (i j : ι) (h : i ≤ j), g j ∘ₗ f i j h = f' i j h ∘ₗ g i)
    (hinj : ∀ i, Function.Injective (g i)) :
    Function.Injective (Module.DirectLimit.map g hg) := by
  intro z w hzw
  obtain ⟨i, x, y, rfl, rfl⟩ := Module.DirectLimit.exists_of₂ z w
  rw [Module.DirectLimit.map_apply_of, Module.DirectLimit.map_apply_of] at hzw
  obtain ⟨j, hij, hj⟩ := Module.DirectLimit.exists_eq_of_of_eq hzw
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← hg i j hij] at hj
  rw [← Module.DirectLimit.of_f (hij := hij), ← Module.DirectLimit.of_f (hij := hij) (x := y),
    hinj j hj]

end DCAG.ColimitRingsFlat

/-! ### A colimit of faithfully flat algebras is faithfully flat -/

open scoped Classical in
/-- A directed colimit of flat `R`-modules is flat. See also [SGA, 3 V 4.1.2], [SGA, 4 V 1.2],
[SGA, 4 VI 8.6.4], [SGA, 4 XVII 5.5.1.2], [EGA, 0 6.2.3]. -/
@[ega "0 6.1.2" "directed colimits"]
theorem directLimit_flat
    {R : Type*} [CommRing R] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    [DecidableEq ι]
    {G : ι → Type*} [(i : ι) → AddCommGroup (G i)] [(i : ι) → Module R (G i)]
    (f : (i j : ι) → i ≤ j → G i →ₗ[R] G j)
    [DirectedSystem G (fun i j h ↦ f i j h)]
    (hflat : ∀ i, Module.Flat R (G i)) :
    Module.Flat R (Module.DirectLimit G f) := by
  rw [Module.Flat.iff_rTensor_injectiveₛ]
  intro P _ _ N
  set eN := TensorProduct.directLimitRight f (N : Type _) with heN
  set eP := TensorProduct.directLimitRight f P with heP
  set g : (i : ι) → TensorProduct R N (G i) →ₗ[R] TensorProduct R P (G i) :=
    fun i ↦ LinearMap.rTensor (G i) N.subtype with hg
  have hgc : ∀ (i j : ι) (h : i ≤ j),
      g j ∘ₗ LinearMap.lTensor (N : Type _) (f i j h)
        = LinearMap.lTensor P (f i j h) ∘ₗ g i := by
    intro i j h
    ext x y
    simp [hg]
  have hds : DirectedSystem (fun i ↦ TensorProduct R P (G i))
      (fun i j h ↦ LinearMap.lTensor P (f i j h)) := inferInstance
  have hinj : ∀ i, Function.Injective (g i) := fun i ↦
    Module.Flat.rTensor_preserves_injective_linearMap (M := G i) N.subtype N.injective_subtype
  have heq : LinearMap.rTensor (Module.DirectLimit G f) N.subtype
      = (eP.symm.toLinearMap ∘ₗ (Module.DirectLimit.map g hgc).comp eN.toLinearMap) := by
    apply TensorProduct.ext'
    intro n x
    induction x using Module.DirectLimit.induction_on with
    | _ i y =>
      simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
      rw [heN, TensorProduct.directLimitRight_tmul_of, Module.DirectLimit.map_apply_of, heP,
        show g i (n ⊗ₜ y) = (N.subtype n) ⊗ₜ y from by simp [hg],
        ← TensorProduct.directLimitRight_tmul_of f P (N.subtype n) y]
      simp
  rw [heq]
  exact eP.symm.injective.comp
    ((DCAG.ColimitRingsFlat.flat_directLimit.map_inj_aux g hgc hinj).comp eN.injective)

/-! ### A colimit of flat modules is flat -/

open Module

/-- A map of direct limits induced by injective component maps is injective. -/
theorem directLimit_map_injective
    {R : Type*} [Ring R]
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] [DecidableEq ι]
    {G : ι → Type*} [(i : ι) → AddCommGroup (G i)] [(i : ι) → Module R (G i)]
    {f : (i j : ι) → i ≤ j → G i →ₗ[R] G j}
    {G' : ι → Type*} [(i : ι) → AddCommGroup (G' i)] [(i : ι) → Module R (G' i)]
    {f' : (i j : ι) → i ≤ j → G' i →ₗ[R] G' j}
    [DirectedSystem G' (fun i j h ↦ f' i j h)]
    (g : (i : ι) → G i →ₗ[R] G' i)
    (hg : ∀ (i j : ι) (h : i ≤ j), g j ∘ₗ f i j h = f' i j h ∘ₗ g i)
    (hinj : ∀ i, Function.Injective (g i)) :
    Function.Injective (Module.DirectLimit.map g hg) := by
  exact DCAG.ColimitRingsFlat.flat_directLimit.map_inj_aux g hg hinj

/-- The direct limit (colimit) of a directed system of flat $R$-modules is flat. See also
[EGA, 0 6.3.4], [SGA, 3 V 4.1.2], [SGA, 4 V 1.2], [SGA, 4 VI 8.6.4], [SGA, 4 XVII 5.5.1.2],
[SGA, 4 XVII 5.5.6.3], [EGA, 0 6.1.2], [EGA, 0 6.2.3]. -/
@[stacks 05UT]
theorem Module.Flat.directLimit
    {R : Type*} [CommRing R]
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] [DecidableEq ι]
    (G : ι → Type*) [(i : ι) → AddCommGroup (G i)] [(i : ι) → Module R (G i)]
    (f : (i j : ι) → i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (fun i j h ↦ f i j h)]
    [∀ i, Module.Flat R (G i)] :
    Module.Flat R (Module.DirectLimit G f) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ p hp
  let g (i : ι) : TensorProduct R N (G i) →ₗ[R] TensorProduct R N' (G i) := p.rTensor (G i)
  have hg (i j : ι) (h : i ≤ j) :
      g j ∘ₗ (f i j h).lTensor N = (f i j h).lTensor N' ∘ₗ g i := by
    simp only [g, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  have hinj : Function.Injective (Module.DirectLimit.map g hg) :=
    directLimit_map_injective g hg fun _ ↦ Module.Flat.rTensor_preserves_injective_linearMap p hp
  have hsq (z) : p.rTensor (Module.DirectLimit G f) ((TensorProduct.directLimitRight f N).symm z) =
      (TensorProduct.directLimitRight f N').symm (Module.DirectLimit.map g hg z) := by
    refine Module.DirectLimit.induction_on z fun i z ↦ ?_
    induction z with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul n x => simp only [TensorProduct.directLimitRight_symm_of_tmul, LinearMap.rTensor_tmul,
        Module.DirectLimit.map_apply_of, g]
  refine Function.Injective.of_comp_right (g := (TensorProduct.directLimitRight f N).symm) ?_
    (TensorProduct.directLimitRight f N).symm.surjective
  rw [show _ ∘ _ = _ from funext hsq]
  exact (TensorProduct.directLimitRight f N').symm.injective.comp hinj
