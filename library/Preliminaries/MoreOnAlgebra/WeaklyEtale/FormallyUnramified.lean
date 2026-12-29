/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/WeaklyEtale/FormallyUnramified.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.Smooth.Fiber
public import Preliminaries.Tags.StacksAttribute

@[expose] public section

/-!
# Flat multiplication maps are formally unramified

Let `A → B` be a map of commutative rings. If the multiplication map `B ⊗[A] B → B` is flat,
then `B` is formally unramified over `A`. Adding finiteness hypotheses upgrades this: if the
map is of finite type, then it is unramified; if it is flat and of finite presentation, then it
is étale. Consequently, a weakly étale map of finite presentation is étale.

## Main results

* `formallyUnramified_of_flat_lmul` (Stacks 092M): flatness of the multiplication map implies
  formal unramifiedness.

## Implementation notes

The multiplication map is `Algebra.TensorProduct.lmul' A`. Formal unramifiedness is expressed
by `Algebra.FormallyUnramified A B`, whose defining condition is that the module of Kähler
differentials is subsingleton.

The three assertions of Stacks 0CKP are bundled in one proposition to retain both numbered
conclusions and the concluding weakly étale case of the source lemma.

## References

* [Stacks Project, Tag 092M](https://stacks.math.columbia.edu/tag/092M)
* [Stacks Project, Tag 0CKP](https://stacks.math.columbia.edu/tag/0CKP)
* [Olivier-AF]
* [Ferrand-epi]
-/

open scoped TensorProduct

universe u v

/-- If the multiplication map `B ⊗[A] B → B` is flat, then `B` is formally unramified
over `A`. -/
@[stacks 092M]
theorem formallyUnramified_of_flat_lmul (A : Type u) (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B]
    (h : (Algebra.TensorProduct.lmul' A (S := B)).Flat) :
    Algebra.FormallyUnramified A B := by
  let f := Algebra.TensorProduct.lmul' A (S := B)
  let : Algebra (B ⊗[A] B) B := f.toRingHom.toAlgebra
  have hf : Function.Surjective f := fun b => ⟨1 ⊗ₜ[A] b, by simp [f]⟩
  have hflat : Module.Flat (B ⊗[A] B) B := by
    simpa [RingHom.Flat, f] using h
  have hpure : (RingHom.ker f).Pure := Module.Flat.of_linearEquiv
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId (B ⊗[A] B) B) hf).toLinearEquiv
  exact ⟨(Ideal.cotangent_subsingleton_iff _).mpr (Ideal.isIdempotentElem_of_pure _)⟩
