/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Coherent/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.CommutativeAlgebra.Module.FinitePresentation.TensorProductPi

/-!
# Chase's theorem: coherence and products of flat modules

## Main results

* `IsCoherentRing.tfae_flat_pi`: a commutative ring is coherent if and only if products of flat
  modules are flat, if and only if all powers `R^A` are flat.
* `TensorProduct.piRightHom_rTensor_apply`, `TensorProduct.piScalarRightHom_rTensor_apply`: the maps
  from `N ⊗ ∏ Q α` to `∏ N ⊗ Q α` are natural in `N`.

## Implementation notes

The index sets and the modules of the families are in the universe of `R`.

## References

* [StacksProject 05CZ](https://stacks.math.columbia.edu/tag/05CZ)
* [Chase, *Direct products of modules*, Theorem 2.1]
-/

@[expose] public section

universe u

namespace TensorProduct

section Naturality

open Function LinearMap

variable {R : Type*} [CommRing R] {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
  [AddCommGroup N₂] [Module R N₂]

/-- `TensorProduct.piRightHom` is natural in the left tensor factor. -/
lemma piRightHom_rTensor_apply {A : Type*} (Q : A → Type*) [∀ α, AddCommGroup (Q α)]
    [∀ α, Module R (Q α)] (h : N₁ →ₗ[R] N₂) (x : N₁ ⊗[R] (∀ α, Q α)) (α : A) :
    piRightHom R R N₂ Q (rTensor (∀ α, Q α) h x) α = rTensor (Q α) h (piRightHom R R N₁ Q x α) := by
  induction x using TensorProduct.inductionOn with
  | tmul n q => simp
  | add x y hx hy => simp [hx, hy]

/-- `TensorProduct.piScalarRightHom` is natural in the left tensor factor. -/
lemma piScalarRightHom_rTensor_apply (A : Type*) (h : N₁ →ₗ[R] N₂)
    (x : N₁ ⊗[R] (A → R)) (α : A) :
    piScalarRightHom R R N₂ A (rTensor (A → R) h x) α = h (piScalarRightHom R R N₁ A x α) := by
  induction x using TensorProduct.inductionOn with
  | tmul n q => simp
  | add x y hx hy => simp [hx, hy]

end Naturality

end TensorProduct

section Chase

open Function LinearMap TensorProduct

/-- For a commutative ring `R` the following are equivalent: `R` is coherent; every product of flat
`R`-modules is flat; the module `R^A` is flat for every set `A`. -/
@[stacks 05CZ]
theorem IsCoherentRing.tfae_flat_pi (R : Type u) [CommRing R] :
    List.TFAE
      [IsCoherentRing R,
        ∀ (A : Type u) (Q : A → Type u) [∀ α, AddCommGroup (Q α)] [∀ α, Module R (Q α)],
          (∀ α, Module.Flat R (Q α)) → Module.Flat R (∀ α, Q α),
        ∀ A : Type u, Module.Flat R (A → R)] := by
  tfae_have 1 → 2 := by
    intro hR A Q _ _ hQ
    rw [Module.Flat.iff_rTensor_injective]
    intro I hI
    have hfp : Module.FinitePresentation R ↥I :=
      hR.isCoherent.fg_submodule_finitePresentation I hI
    have h12 := ((Module.FinitePresentation.tfae_piRightHom_bijective R ↥I).out 1 2).mp hfp
    have hbij : Bijective (piRightHom R R ↥I Q) := h12 A Q
    intro x y hxy
    refine hbij.injective (funext fun α ↦ ?_)
    refine (Module.Flat.iff_rTensor_injective.mp (hQ α) hI) ?_
    rw [← piRightHom_rTensor_apply, ← piRightHom_rTensor_apply, hxy]
  tfae_have 2 → 3 := fun h A ↦ h A (fun _ ↦ R) fun _ ↦ inferInstance
  tfae_have 3 → 1 := by
    intro h
    refine ⟨⟨inferInstance, ?_⟩⟩
    intro I hI
    have hfin : Module.Finite R ↥I := Module.Finite.iff_fg.mpr hI
    have hsurj := ((Module.Finite.tfae_piRightHom_surjective R ↥I).out 1 4).mp hfin
    have hself : Module.FinitePresentation R R := inferInstance
    have hbijR := ((Module.FinitePresentation.tfae_piRightHom_bijective R R).out 1 4).mp hself
    refine ((Module.FinitePresentation.tfae_piRightHom_bijective R ↥I).out 4 1).mp fun A ↦ ?_
    refine ⟨fun x y hxy ↦ ?_, hsurj A⟩
    refine (Module.Flat.iff_rTensor_injective.mp (h A) hI) ?_
    have hR : Bijective (piScalarRightHom R R R A) := hbijR A
    refine hR.injective (funext fun α ↦ ?_)
    rw [piScalarRightHom_rTensor_apply, piScalarRightHom_rTensor_apply, hxy]
  tfae_finish

end Chase
