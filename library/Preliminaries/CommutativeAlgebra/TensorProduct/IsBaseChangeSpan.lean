/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/TensorProduct/IsBaseChangeSpan.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.IsTensorProduct

/-!
# Generators of a base change

## Main results

* `IsBaseChange.span_range_eq_top`: the image of `M` generates the base change of `M` along `R → S`
  over `S`.
-/

@[expose] public section

namespace IsBaseChange

/-- If `N` is the base change of `M` along `R → S`, the image of `M` spans `N` over `S`. -/
theorem span_range_eq_top {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    Submodule.span S (Set.range f) = ⊤ :=
  eq_top_iff.2 fun n _ ↦
    hf.inductionOn (motive := (· ∈ Submodule.span S (Set.range f))) n
      (fun m ↦ Submodule.subset_span ⟨m, rfl⟩)
      (fun s _ hn ↦ Submodule.smul_mem _ s hn) (fun _ _ ↦ Submodule.add_mem _)

end IsBaseChange
