/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFunctor/Adjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.AffineSections
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison

/-!
# Maps out of a completion are maps into the inverse limit

Let `X` be a locally Noetherian scheme, `I` a quasi-coherent ideal sheaf on `X`, `G` a coherent
`𝒪_X`-module and `(F_n)` a coherent adic system along `I`. A morphism `G^∧ ⟶ (F_n)` in
`Coh(X, I)` is the same thing as a morphism `G ⟶ lim F_n` of `𝒪_X`-modules: the completion
functor of Stacks 0880 is, on morphisms out of a coherent module, left adjoint to taking the
inverse limit.

## Main results

* `DCAG.Algebraization.comp_eq_zero_of_idealPowerMultiple_eq_bot` — a morphism whose target is
  annihilated by `I ^ n` kills the subsheaf `I ^ n` of its source.

## References

* [Stacks Project, Tag 0880](https://stacks.math.columbia.edu/tag/0880)
* [Stacks Project, Tag 087W](https://stacks.math.columbia.edu/tag/087W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace DCAG.Algebraization

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

/-! ### A morphism into a module annihilated by `I ^ n` kills `I ^ n` of its source -/

/-- If the subsheaf `I ^ n N` of `N` vanishes then `I(U) ^ n` annihilates the sections of `N`
over every affine open `U`. -/
public theorem idealPower_smul_sections_eq_bot_of_idealPowerMultiple_eq_bot {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) (N : X.Modules) (hN : idealPowerMultiple I n N = ⊥)
    (U : X.affineOpens) :
    I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(N, U)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  have hgen := (idealPowerMultiple_le_iff I n N (idealPowerMultiple I n N)).mp le_rfl U
  rw [hN] at hgen
  exact hgen.trans (le_of_eq (SheafOfModules.Submodule.bot_obj N (op U.1)))

/-- A morphism whose target has vanishing `I ^ n`-multiple kills the subsheaf `I ^ n` of its
source, hence factors through the quotient by it. -/
public theorem comp_eq_zero_of_idealPowerMultiple_eq_bot {X : Scheme.{u}}
    (I : X.IdealSheafData) (n : ℕ) {M N : X.Modules} (f : M ⟶ N)
    (hN : idealPowerMultiple I n N = ⊥) :
    ((idealPowerMultiple I n M).ι :
        ((idealPowerMultiple I n M).toSheafOfModules : X.Modules) ⟶ M) ≫ f =
      (0 : ((idealPowerMultiple I n M).toSheafOfModules : X.Modules) ⟶ _) := by
  have hker := DCAG.Coherent.idealPowerMultiple_le_kernelSubmodule I n f
    (idealPower_smul_sections_eq_bot_of_idealPowerMultiple_eq_bot I n N hN)
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext x
  have hx := hker (op V) x.property
  rwa [kernelSubmodule_toSubmodule_obj] at hx

end DCAG.Algebraization

end
