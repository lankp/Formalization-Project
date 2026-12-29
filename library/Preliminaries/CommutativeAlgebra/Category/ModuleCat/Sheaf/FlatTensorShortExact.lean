/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatTensorShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.Tensor
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Tensoring a short exact sequence with flat quotient

For a short exact sequence `0 → F'' → F' → F → 0` of modules over a commutative ring whose
quotient `F` is flat, tensoring with any module `G` gives a short exact sequence
`0 → F'' ⊗ G → F' ⊗ G → F ⊗ G → 0`. Injectivity of the first map is proved with character
modules: flatness of `F` makes the character-module dual of `F'' → F'` a split surjection.

## Main results

* `dual_lTensor_surjective_of_postcomp`: surjectivity of postcomposition with
  `CharacterModule.dual a` implies surjectivity of `CharacterModule.dual (LinearMap.lTensor G a)`.

## References

* [Stacks Project, Tag 00HL](https://stacks.math.columbia.edu/tag/00HL)
-/

open LinearMap TensorProduct CharacterModule

/-- If postcomposition with `CharacterModule.dual a` is surjective as a map
`(G →ₗ[R] CharacterModule F') → (G →ₗ[R] CharacterModule F'')`, then the dual map
`CharacterModule.dual (LinearMap.lTensor G a)` is surjective. -/
theorem dual_lTensor_surjective_of_postcomp
    {R : Type*} [CommRing R]
    {F'' F' : Type*} [AddCommGroup F''] [AddCommGroup F']
    [Module R F''] [Module R F'] (a : F'' →ₗ[R] F')
    (G : Type*) [AddCommGroup G] [Module R G]
    (hsurj : ∀ ξ : G →ₗ[R] CharacterModule F'',
      ∃ η : G →ₗ[R] CharacterModule F', CharacterModule.dual a ∘ₗ η = ξ) :
    Function.Surjective (CharacterModule.dual (LinearMap.lTensor G a)) := by
  have hsq : ∀ η : G →ₗ[R] CharacterModule F',
      CharacterModule.dual (LinearMap.lTensor G a) (CharacterModule.homEquiv η)
        = CharacterModule.homEquiv (CharacterModule.dual a ∘ₗ η) := by
    intro η
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul g m => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  intro χ
  obtain ⟨η, hη⟩ := hsurj (CharacterModule.homEquiv.symm χ)
  exact ⟨CharacterModule.homEquiv η, by rw [hsq η, hη, LinearEquiv.apply_symm_apply]⟩
