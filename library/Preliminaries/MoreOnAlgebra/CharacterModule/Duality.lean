/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/CharacterModule/Duality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.CharacterModule

/-!
# Character duality is exact

The character module of an `R`-module `M` is `Hom_ℤ(M, ℚ/ℤ)`.

## Main results

* `CharacterModule.dual_exact`: character duality turns an exact pair of linear maps into an exact
  pair.

## References

* [Stacks Project, Tag 01DA](https://stacks.math.columbia.edu/tag/01DA)
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CharacterModule

/-- If `f` and `g` are exact, their duals are exact in the opposite order. -/
theorem dual_exact {R : Type u} [CommRing R]
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : Function.Exact f g) :
    Function.Exact (dual (R := R) g) (dual (R := R) f) := by
  rw [LinearMap.exact_iff]
  apply le_antisymm
  · intro χ hχ
    rw [LinearMap.mem_ker] at hχ
    let gr : B →+ LinearMap.range g := g.toAddMonoidHom.rangeRestrict
    have hgr : Function.Surjective gr := AddMonoidHom.rangeRestrict_surjective _
    have hker : gr.ker ≤ χ.ker := fun x hx ↦ by
      obtain ⟨a, rfl⟩ := (h x).mp (congr_arg Subtype.val (AddMonoidHom.mem_ker.mp hx))
      exact DFunLike.congr_fun hχ a
    let χrange : LinearMap.range g →+ AddCircle (1 : ℚ) :=
      gr.liftOfRightInverse (Function.surjInv hgr)
        (Function.rightInverse_surjInv hgr) ⟨χ, hker⟩
    obtain ⟨ψ, hψ⟩ :=
      (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
        (LinearMap.range g).subtype.toAddMonoidHom
        (Submodule.injective_subtype (LinearMap.range g)) χrange
    refine ⟨ψ, DFunLike.ext _ _ fun b ↦ (DFunLike.congr_fun hψ ⟨g b, b, rfl⟩).trans ?_⟩
    exact gr.liftOfRightInverse_comp_apply (Function.surjInv hgr)
      (Function.rightInverse_surjInv hgr) ⟨χ, hker⟩ b
  · rintro ψ ⟨χ, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← dual_comp, h.linearMap_comp_eq_zero,
      dual_zero, LinearMap.zero_apply]

end CharacterModule
