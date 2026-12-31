/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/ExtVanishingAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Morphisms of modules and their sections

## Main results

* `DCAG.RegularSequence.mono_of_injective_app`: a morphism of `𝒪_X`-modules which is injective on
  sections over every open is a monomorphism.
* `DCAG.RegularSequence.tilde_hom_ext`: two morphisms out of `M^~` agree as soon as they agree on
  global sections.

## References

* [Stacks Project, Tag 01HV](https://stacks.math.columbia.edu/tag/01HV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe w v u

namespace DCAG.RegularSequence

/-- A morphism of `𝒪_X`-modules which is injective on sections over every open is a monomorphism. -/
theorem mono_of_injective_app {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ U : X.Opens, Function.Injective (φ.app U)) : Mono φ where
  right_cancellation {Z} g₁ g₂ hg := by
    refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
    ext x
    exact h U (congrArg (fun ψ : Z ⟶ N ↦ ψ.app U x) hg)

/-- Two morphisms out of `M^~` agree as soon as they agree on global sections. -/
theorem tilde_hom_ext {R : CommRingCat.{u}} {M : ModuleCat.{u} R} {N : (Spec R).Modules}
    (φ ψ : (tilde.functor R).obj M ⟶ N)
    (h : moduleSpecΓFunctor.map φ = moduleSpecΓFunctor.map ψ) : φ = ψ :=
  (tilde.adjunction.homEquiv M N).injective (by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, h])

end DCAG.RegularSequence
