/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/TorsionFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.Tags.StacksAttribute

/-!
# Torsion-free modules

Torsion-freeness is preserved by flat base change of domains and by extensions, it may be checked
at the maximal ideals, and a finite module over a domain is torsion-free exactly when it embeds
into a finite free module. Over a Noetherian domain a nonzero finite module is torsion-free exactly
when its only associated prime is zero, exactly when it satisfies `(S₁)` with zero in its support.
Over a Dedekind domain a finite torsion-free module is projective.

## Main results

* `isTorsionFree_of_injective_of_exact`: an extension of torsion-free modules is torsion-free.

## References

* [Stacks Project, Tag 0AXM](https://stacks.math.columbia.edu/tag/0AXM)
* [Stacks Project, Tag 0AUS](https://stacks.math.columbia.edu/tag/0AUS)
* [Stacks Project, Tag 0AUT](https://stacks.math.columbia.edu/tag/0AUT)
* [Stacks Project, Tag 0AUU](https://stacks.math.columbia.edu/tag/0AUU)
* [Stacks Project, Tag 0AUV](https://stacks.math.columbia.edu/tag/0AUV)
* [Stacks Project, Tag 0AUW](https://stacks.math.columbia.edu/tag/0AUW)
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u v w x

/-- For an injective exact pair of module maps, if the source and target modules are torsion-free,
then the middle module is torsion-free. -/
@[stacks 0AUS]
theorem isTorsionFree_of_injective_of_exact
    {R : Type u} [Semiring R]
    {M : Type v} {M' : Type w} {M'' : Type x}
    [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M']
    [AddCommGroup M''] [Module R M'']
    (f : M →ₗ[R] M') (g : M' →ₗ[R] M'')
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    [Module.IsTorsionFree R M] [Module.IsTorsionFree R M''] :
    Module.IsTorsionFree R M' := by
  refine ⟨fun r hr y₁ y₂ hy ↦ ?_⟩
  have hgy : g y₁ = g y₂ := hr.isSMulRegular <| by
    simpa only [map_smul] using congrArg g hy
  have hdiff : g (y₁ - y₂) = 0 := by simp [hgy]
  obtain ⟨m, hm⟩ := (hfg (y₁ - y₂)).mp hdiff
  have hrm : r • m = 0 := hf <| by
    rw [map_zero, map_smul, hm, smul_sub]
    exact sub_eq_zero.mpr hy
  have hm0 : m = 0 := hr.smul_eq_zero_iff_right.mp hrm
  exact sub_eq_zero.mp <| by rw [← hm, hm0, map_zero]

/-! ### Characterizations over a Noetherian domain

For a nonzero finite module over a Noetherian domain, torsion-freeness coincides with embeddability
into a finite free module, with the associated primes reducing to the zero ideal, with Serre's
condition `(S₁)`, and with the absence of embedded associated primes. Property `(S₁)` is written
using the depth and support-dimension inequality at every prime, with the same conventions as
Stacks Project, Tag 031Q. -/

/-! ### Results available in Mathlib

These are stated over a commutative semiring with regular scalars; over a domain the regular
scalars are the nonzero ones, by `Module.isTorsionFree_iff_smul_eq_zero`. -/

add_to_stacks 0536 "(1): torsion elements" Submodule.torsion
add_to_ega "I 7.4.1" "special case" Submodule.torsion
add_to_ega "I 7.4.7" "special case" Submodule.torsion
add_to_stacks 0536 "(2): torsion-free modules" Module.IsTorsionFree
add_to_sga "7 X 2.26" Module.IsTorsionFree
add_to_ega "I 7.4.1" "special case" Module.IsTorsionFree
add_to_ega "I 7.4.7" "special case" Module.IsTorsionFree
add_to_stacks 0536 "(3): torsion modules" Module.IsTorsion
add_to_ega "I 7.4.1" "special case" Module.IsTorsion
add_to_ega "I 7.4.7" "special case" Module.IsTorsion

add_to_stacks 0537 "the torsion submodule" Submodule.torsion
add_to_stacks 0537 "its elements are exactly the torsion elements" Submodule.mem_torsion_iff
add_to_stacks 0537 "the quotient by the torsion submodule is torsion-free"
  Submodule.QuotientTorsion.instIsTorsionFree
add_to_sga "7 I 1.3" "partial" Submodule.QuotientTorsion.instIsTorsionFree
add_to_ega "I 7.4.1" "special case" Submodule.QuotientTorsion.instIsTorsionFree

add_to_stacks 0538 Module.Flat.isTorsionFree
add_to_sga "1 IV 1.3" "more general" Module.Flat.isTorsionFree
add_to_sga "3 XV 4.7" "partial" Module.Flat.isTorsionFree
add_to_ega "0 6.3.4" "more general" Module.Flat.isTorsionFree
add_to_ega "IV 20.1.5" "special case" Module.Flat.isTorsionFree
add_to_ega "IV 21.5.3" "partial" Module.Flat.isTorsionFree

add_to_stacks 0539 "the bridge from trivial torsion submodule to torsion-freeness"
  Submodule.isTorsionFree_iff_torsion_eq_bot
add_to_ega "I 7.4.1" "special case" Submodule.isTorsionFree_iff_torsion_eq_bot

add_to_stacks 0AUR IsLocalizedModule.isTorsionFree

add_to_stacks 0AUW "(1), trivial torsion versus torsion-freeness"
  Submodule.isTorsionFree_iff_torsion_eq_bot
add_to_stacks 0AUW "(3), finite torsion-free modules over a PID are finite free"
  Module.free_iff_isTorsionFree
add_to_sga "6 IX 1.7" "more general" Module.free_iff_isTorsionFree
add_to_ega "0 6.3.4" "more general" Module.free_iff_isTorsionFree

add_to_stacks 0AUX "the semilinear form specializes to linear maps over a domain"
  LinearMap.instIsTorsionFree
