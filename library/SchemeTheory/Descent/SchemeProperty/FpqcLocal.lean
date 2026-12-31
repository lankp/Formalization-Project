/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SchemeProperty/FpqcLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical
public import Preliminaries.Tags.StacksAttribute

/-!
# Monomorphisms and universally injective morphisms are fpqc local on the base

## Main results

* `AlgebraicGeometry.isLocalAtTarget_monomorphisms_fpqc`: being a monomorphism is fpqc local on the
  base.

The two tagged theorems of Mathlib are the statement for universally injective morphisms, see also
[SGA, 3 VIB 2.6] and [SGA, 3 VIB 10.1].

## References

* [Stacks Project, Tag 02KW](https://stacks.math.columbia.edu/tag/02KW)
* [Stacks Project, Tag 02YK](https://stacks.math.columbia.edu/tag/02YK)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

add_to_stacks 02KW AlgebraicGeometry.UniversallyInjective.isStableUnderBaseChange
add_to_stacks 02KW AlgebraicGeometry.universallyInjective_isZariskiLocalAtTarget

/-- Being a monomorphism of schemes is fpqc local on the base. See also [EGA, IV 2.7.1],
[SGA, 4 IV 8.5.5]. -/
@[stacks 02YK]
instance isLocalAtTarget_monomorphisms_fpqc :
    (MorphismProperty.monomorphisms Scheme.{u}).IsLocalAtTarget Scheme.fpqcPrecoverage := by
  refine .mk_of_isStableUnderBaseChange fun f 𝒰 h ↦ ⟨fun a b hab ↦ ?_⟩
  apply eq_of_zeroHypercover_target
    (s := a ≫ f) (t := f) (𝒰 := 𝒰) (hf := rfl) (hg := hab.symm)
  intro i
  have : Mono (Limits.pullback.snd f (𝒰.f i)) := h i
  apply (cancel_mono (Limits.pullback.snd f (𝒰.f i))).1
  simp only [Limits.pullback.map, Limits.pullback.lift_snd]

end AlgebraicGeometry
