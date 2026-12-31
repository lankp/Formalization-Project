/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/Generators/TensorGloballyGenerated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Generators under a change of rings along an isomorphism

## Main results

* `DCAG.SheafOfModules.span_eq_top_of_ringEquiv`: a family that generates a module over `R`
  generates it over an isomorphic ring that acts in the same way.
-/

@[expose] public section

universe u

namespace DCAG.SheafOfModules

/-- Let `R ≃+* S` be an isomorphism of rings that act on `M` in the same way.  A family that
generates `M` over `R` generates it over `S`. -/
lemma span_eq_top_of_ringEquiv
    {R S M I : Type*} [Semiring R] [Semiring S] [AddCommMonoid M]
    (instR : Module R M) (instS : Module S M) (e : R ≃+* S)
    (he : letI := instR; letI := instS; ∀ (r : R) (m : M), e r • m = r • m) (f : I → M)
    (hf : letI := instR; Submodule.span R (Set.range f) = ⊤) :
    letI := instS; Submodule.span S (Set.range f) = ⊤ := by
  let _ := instR
  let _ := instS
  refine top_unique fun m _ ↦ ?_
  have hm' : m ∈ Submodule.span R (Set.range f) := by rw [hf]; trivial
  refine Submodule.span_induction (p := fun x _ ↦ x ∈ Submodule.span S (Set.range f))
    ?_ ?_ ?_ ?_ hm'
  · rintro y ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  · exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    exact Submodule.add_mem _ hy hz
  · intro a y _ hy
    rw [← he a y]
    exact Submodule.smul_mem _ (e a) hy

end DCAG.SheafOfModules

end
