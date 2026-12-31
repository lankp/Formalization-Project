/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/WeaklyEtale/FormallyUnramified.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Unramified.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Flat multiplication maps are formally unramified

## Main results

* `Algebra.FormallyUnramified.of_flat_lmul`: `B` is formally unramified over `A` if the
  multiplication map `B ⊗[A] B → B` is flat.

## References

* [Stacks Project, Tag 092M](https://stacks.math.columbia.edu/tag/092M)
-/

@[expose] public section

open scoped TensorProduct

universe u v

/-- An algebra with flat multiplication map is formally unramified. -/
@[stacks 092M]
theorem Algebra.FormallyUnramified.of_flat_lmul (A : Type u) (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B]
    (h : (Algebra.TensorProduct.lmul' A (S := B)).Flat) :
    Algebra.FormallyUnramified A B := by
  let f := Algebra.TensorProduct.lmul' A (S := B)
  let : Algebra (B ⊗[A] B) B := f.toRingHom.toAlgebra
  have hf : Function.Surjective f := fun b ↦ ⟨1 ⊗ₜ[A] b, by simp [f]⟩
  have hflat : Module.Flat (B ⊗[A] B) B := by
    simpa [RingHom.Flat, f] using h
  have hpure : (RingHom.ker f).Pure := Module.Flat.of_linearEquiv
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId (B ⊗[A] B) B) hf).toLinearEquiv
  exact ⟨(Ideal.cotangent_subsingleton_iff _).mpr (Ideal.isIdempotentElem_of_pure _)⟩
