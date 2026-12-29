/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The kernel of a surjective quasi-isomorphism of complexes of modules, on elements

The homology exact sequence of `0 → Ker φ → K → L → 0` shows that the kernel of a surjective
quasi-isomorphism `φ : K ⟶ L` is acyclic: Mathlib's
`CategoryTheory.ShortComplex.ShortExact.acyclic_X₁`.  This file reads the statement on elements for
complexes of modules.

## Main results

* `HomologicalComplex.exists_d_eq_of_epi_of_quasiIso`: a cycle killed by a surjective
  quasi-isomorphism is the boundary of an element killed by it.

## Tags

homological complex, quasi-isomorphism, acyclic kernel, module
-/

public section

universe u v w

open CategoryTheory Limits

namespace HomologicalComplex

variable {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}

/-- The kernel of a surjective quasi-isomorphism `φ : K ⟶ L` of complexes of modules is acyclic, on
elements: a cycle `z` of `K` with `φ z = 0` is the boundary of an element `y` with `φ y = 0`.  The
acyclicity is `CategoryTheory.ShortComplex.ShortExact.acyclic_X₁`, for the short exact sequence
`0 → Ker φ → K → L → 0`. -/
theorem exists_d_eq_of_epi_of_quasiIso {K L : HomologicalComplex (ModuleCat.{v} R) c}
    (φ : K ⟶ L) [Epi φ] [QuasiIso φ] {i j k : ι} (hi : c.prev j = i) (hk : c.next j = k)
    (z : K.X j) (hdz : K.d j k z = 0) (hφz : φ.f j z = 0) :
    ∃ y : K.X i, φ.f i y = 0 ∧ K.d i j y = z := by
  have hS : (ShortComplex.mk _ _ (kernel.condition φ)).ShortExact :=
    { exact := ShortComplex.exact_kernel φ }
  have hι (l : ι) : Function.Injective ((kernel.ι φ).f l) :=
    (ModuleCat.mono_iff_injective _).1 (inferInstanceAs
      (Mono ((HomologicalComplex.eval _ _ l).map (kernel.ι φ))))
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (hS.exact.map (HomologicalComplex.eval _ _ j)) z hφz
  replace hw : (kernel.ι φ).f j w = z := hw
  have hdw : (kernel φ).d j k w = 0 := hι k <| by
    rw [map_zero, ← hdz, ← hw]
    exact (ConcreteCategory.congr_hom ((kernel.ι φ).comm j k) w).symm
  obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((exactAt_iff' _ i j k hi hk).1 (hS.acyclic_X₁ ‹_› j)) w hdw
  refine ⟨(kernel.ι φ).f i v, ?_, ?_⟩
  · exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (kernel.condition φ) i) v
  · rw [← hw, ← hv]
    exact ConcreteCategory.congr_hom ((kernel.ι φ).comm i j) v

end HomologicalComplex
