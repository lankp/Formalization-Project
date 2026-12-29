/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/CharacterModule/Duality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Preliminaries.Tags.StacksAttribute

/-!
# Character duality on modules

Let `R` be a commutative ring. Sending an `R`-module `M` to its character module
`M^∨ = Hom_ℤ(M, ℚ/ℤ)`, with the `R`-action `(r • φ)(x) = φ(r • x)`, is a contravariant functor
on `R`-modules. This functor is exact, and the evaluation map `M → (M^∨)^∨` is injective. Here
`ℚ/ℤ` is `AddCircle (1 : ℚ)` and `M^∨` is `CharacterModule M`.

## Main results

* `CharacterModule.dual_exact`: character duality turns an exact pair of linear maps into an
  exact pair.

## References

* [Stacks Project, Tag 01D9](https://stacks.math.columbia.edu/tag/01D9)
* [Stacks Project, Tag 01DA](https://stacks.math.columbia.edu/tag/01DA)
* [Stacks Project, Tag 01DB](https://stacks.math.columbia.edu/tag/01DB)
* [Stacks Project, Tag 08WQ](https://stacks.math.columbia.edu/tag/08WQ)
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CharacterModule

/-- Character duality is exact on linear maps: if `f` and `g` are exact then so are their
duals, in the opposite order. -/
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

end
