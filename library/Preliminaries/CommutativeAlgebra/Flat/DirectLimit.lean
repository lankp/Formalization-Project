/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/DirectLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.Tags.StacksAttribute

/-!
# Flatness and directed colimits

Let `{R_i, φ_{ii'}}` be a system of commutative rings over a directed set `I`, and let
`R = colim_i R_i` be its direct limit.

1. If `M` is an `R`-module which is flat as an `R_i`-module for every `i`, via the
   structure map `R_i → R`, then `M` is flat as an `R`-module.
2. For each `i` let `M_i` be a flat `R_i`-module, and for `i ≤ i'` let
   `f_{ii'} : M_i → M_{i'}` be a `φ_{ii'}`-semilinear map with `f_{ii} = id` and
   `f_{i'i''} ∘ f_{ii'} = f_{ii''}`. Then `M = colim_i M_i` is a flat `R`-module.

Over a fixed commutative ring, a directed colimit of flat modules is flat, and a directed
colimit of faithfully flat algebras is faithfully flat.

## Main results

* `DCAG.ColimitRingsFlat.flat_directLimit`, `directLimit_flat` and `colimit_flat_of_flat`:
  over a fixed commutative ring, a directed colimit of flat modules is flat.
* `directLimit_map_injective`: a map of direct limits induced by injective component maps is
  injective.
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
    [DirectedSystem G' (fun i j h => (f' i j h : G' i → G' j))]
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

@[expose] public section

open scoped Classical in
/-- A directed colimit of flat `R`-modules is flat.

Write `M = colim_i G_i`. By the flatness criterion
`Module.Flat.iff_rTensor_injectiveₛ` it suffices to show that for every `R`-module `P`
and submodule `N ⊆ P` the map `N ⊗ M → P ⊗ M` induced by `N.subtype` is injective.

Tensoring commutes with directed colimits, so `TensorProduct.directLimitRight` gives
`R`-linear isomorphisms `N ⊗ M ≃ colim_i (N ⊗ G_i)` and `P ⊗ M ≃ colim_i (P ⊗ G_i)`.
Under them the map in question is conjugate to `Module.DirectLimit.map` of the
componentwise maps `N ⊗ G_i → P ⊗ G_i`: this is naturality of `directLimitRight` in the
second tensor factor, and on a pure tensor `n ⊗ of_i y` both sides return
`of_i (N.subtype n ⊗ y)`.

Each component is injective because `G_i` is flat, and componentwise injectivity
propagates to the colimit map: an element of the source colimit comes from some stage,
and if two such have equal images then their images agree already at a later stage,
where injectivity at that stage applies. Conjugating back gives the claim. -/
@[ega "0 6.1.2",
  ega "0 6.2.3" "constant ring system",
  sga "3 V 4.1.2" "partial",
  sga "4 V 1.2" "special case",
  sga "4 VI 8.6.4" "special case",
  sga "4 XVII 5.5.1.2" "partial"]
theorem directLimit_flat
    {R : Type*} [CommRing R] {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    [DecidableEq ι]
    {G : ι → Type*} [(i : ι) → AddCommGroup (G i)] [(i : ι) → Module R (G i)]
    (f : (i j : ι) → i ≤ j → G i →ₗ[R] G j)
    [DirectedSystem G (fun i j h => f i j h)]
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

@[expose] public section

open Module

/-- A map of direct limits induced by injective component maps is injective. -/
theorem directLimit_map_injective
    {R : Type*} [Ring R]
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] [DecidableEq ι]
    {G : ι → Type*} [(i : ι) → AddCommGroup (G i)] [(i : ι) → Module R (G i)]
    {f : (i j : ι) → i ≤ j → G i →ₗ[R] G j}
    {G' : ι → Type*} [(i : ι) → AddCommGroup (G' i)] [(i : ι) → Module R (G' i)]
    {f' : (i j : ι) → i ≤ j → G' i →ₗ[R] G' j}
    [DirectedSystem G' (fun i j h => f' i j h)]
    (g : (i : ι) → G i →ₗ[R] G' i)
    (hg : ∀ (i j : ι) (h : i ≤ j), g j ∘ₗ f i j h = f' i j h ∘ₗ g i)
    (hinj : ∀ i, Function.Injective (g i)) :
    Function.Injective (Module.DirectLimit.map g hg) := by
  exact DCAG.ColimitRingsFlat.flat_directLimit.map_inj_aux g hg hinj

/-- Stacks 05UT: the direct limit (colimit) of a directed system of flat
$R$-modules is flat. -/
@[stacks 05UT,
  ega "0 6.1.2",
  ega "0 6.2.3" "constant ring system",
  ega "0 6.3.4" "partial",
  sga "3 V 4.1.2" "partial",
  sga "4 V 1.2" "special case",
  sga "4 VI 8.6.4" "special case",
  sga "4 XVII 5.5.1.2" "partial",
  sga "4 XVII 5.5.6.3" "partial"]
theorem colimit_flat_of_flat
    {R : Type*} [CommRing R]
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] [DecidableEq ι]
    (G : ι → Type*) [(i : ι) → AddCommGroup (G i)] [(i : ι) → Module R (G i)]
    (f : (i j : ι) → i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (fun i j h => f i j h)]
    [∀ i, Module.Flat R (G i)] :
    Module.Flat R (Module.DirectLimit G f) := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ p hp
  set e : TensorProduct R N (Module.DirectLimit G f) ≃ₗ[R]
      Module.DirectLimit (fun i ↦ TensorProduct R N (G i))
        (fun i j h ↦ LinearMap.lTensor N (f i j h)) :=
    TensorProduct.directLimitRight f N with he
  set e' : TensorProduct R N' (Module.DirectLimit G f) ≃ₗ[R]
      Module.DirectLimit (fun i ↦ TensorProduct R N' (G i))
        (fun i j h ↦ LinearMap.lTensor N' (f i j h)) :=
    TensorProduct.directLimitRight f N' with he'
  set g : (i : ι) → TensorProduct R N (G i) →ₗ[R] TensorProduct R N' (G i) :=
    fun i ↦ LinearMap.rTensor (G i) p with hgdef
  have hg : ∀ (i j : ι) (h : i ≤ j),
      g j ∘ₗ (LinearMap.lTensor N (f i j h)) =
        (LinearMap.lTensor N' (f i j h)) ∘ₗ g i := by
    intro i j h
    simp only [hgdef, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  have hginj : ∀ i, Function.Injective (g i) := fun _ ↦
    Module.Flat.rTensor_preserves_injective_linearMap p hp
  have hDinj : Function.Injective (Module.DirectLimit.map g hg) :=
    directLimit_map_injective g hg hginj
  have hsq : (LinearMap.rTensor (Module.DirectLimit G f) p) ∘ₗ (e.symm : _ →ₗ[R] _) =
      (e'.symm : _ →ₗ[R] _) ∘ₗ (Module.DirectLimit.map g hg) := by
    refine LinearMap.ext fun z ↦ Module.DirectLimit.induction_on z fun i nx ↦ ?_
    refine nx.inductionOn (fun n x ↦ ?_) (fun a b ha hb ↦ ?_)
    · have hgix : g i (n ⊗ₜ[R] x) = p n ⊗ₜ[R] x := by
        simp only [hgdef, LinearMap.rTensor_tmul]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, he',
        TensorProduct.directLimitRight_symm_of_tmul, LinearMap.rTensor_tmul,
        Module.DirectLimit.map_apply_of, hgix]
    · simp only [map_add, LinearMap.comp_apply] at *
      rw [ha, hb]
  have hcomp : Function.Injective
      ((LinearMap.rTensor (Module.DirectLimit G f) p) ∘ₗ (e.symm.toLinearMap)) := by
    rw [hsq]
    exact e'.symm.injective.comp hDinj
  intro a b hab
  refine e.injective (hcomp ?_)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply] using hab
