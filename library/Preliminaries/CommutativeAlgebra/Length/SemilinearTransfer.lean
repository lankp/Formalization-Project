/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Length/SemilinearTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Length

/-!
# Lengths along a surjection of rings

## Main results

* `Module.length_eq_of_surjective_of_addEquiv`: let `φ : R → T` be a surjection of rings, `M` an
  `R`-module and `N` a `T`-module. If the two are isomorphic by a semilinear map, then they have the
  same length.

## References

* [Stacks Project, Tag 00IX](https://stacks.math.columbia.edu/tag/00IX), part (2): length is
  unchanged by a surjective change of rings.
-/

@[expose] public section

/-- Let `φ : R → T` be a surjection of rings, `M` an `R`-module, `N` a `T`-module and `e : N ≃+ M`
with `e (φ r • n) = r • e n`. Then `M` and `N` have the same length. -/
theorem Module.length_eq_of_surjective_of_addEquiv {R T : Type*} [CommRing R] [CommRing T]
    (φ : R →+* T) (hφ : Function.Surjective φ) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module T N] (e : N ≃+ M) (he : ∀ (r : R) (n : N), e (φ r • n) = r • e n) :
    Module.length R M = Module.length T N := by
  let _ : Algebra R T := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  let _ : IsScalarTower R T N := .of_algebraMap_smul fun _ _ ↦ rfl
  exact ({ e with map_smul' := he } : N ≃ₗ[R] M).length_eq.symm.trans
    (Module.length_eq_of_surjective (S := R) (R := T) (M := N)
      (by rwa [RingHom.algebraMap_toAlgebra]))
