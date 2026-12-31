/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/QuasiFinite/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.RingHom.QuasiFinite

/-!
# Descent of quasi-finiteness

## Main results

* `Algebra.QuasiFinite.of_quasiFinite_tensorProduct_of_faithfullyFlat`: quasi-finiteness of algebras
  descends along faithfully flat base change.
* `RingHom.QuasiFinite.codescendsAlong_faithfullyFlat`: the same for ring homomorphisms.

## References

* [Stacks Project, Tag 02KO](https://stacks.math.columbia.edu/tag/02KO)
-/

@[expose] public section

open TensorProduct

universe u

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (T : Type*) [CommRing T] [Algebra R T]

/-- If `T` is a faithfully flat `R`-algebra and `T ⊗[R] S` is quasi-finite over `T`, then `S` is
quasi-finite over `R`. -/
lemma Algebra.QuasiFinite.of_quasiFinite_tensorProduct_of_faithfullyFlat
    [Module.FaithfullyFlat R T] [Algebra.QuasiFinite T (T ⊗[R] S)] :
    Algebra.QuasiFinite R S := by
  refine ⟨fun p hp ↦ ?_⟩
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := T) p
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  let e : q.Fiber (T ⊗[R] S) ≃ₐ[q.ResidueField]
      q.ResidueField ⊗[p.ResidueField] p.Fiber S :=
    (Algebra.TensorProduct.cancelBaseChange _ _ _ _ _).trans
      (Algebra.TensorProduct.cancelBaseChange _ _ _ _ _).symm
  have : Module.Finite q.ResidueField (q.ResidueField ⊗[p.ResidueField] p.Fiber S) :=
    .of_surjective e.toLinearMap e.surjective
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat q.ResidueField

/-- Quasi-finiteness of ring homomorphisms codescends along faithfully flat ring maps. -/
lemma RingHom.QuasiFinite.codescendsAlong_faithfullyFlat :
    RingHom.CodescendsAlong RingHom.QuasiFinite RingHom.FaithfullyFlat := by
  refine .mk _ RingHom.QuasiFinite.respectsIso fun R S T _ _ _ _ _ h h' ↦ ?_
  rw [RingHom.quasiFinite_algebraMap] at h' ⊢
  rw [RingHom.faithfullyFlat_algebraMap_iff] at h
  exact .of_quasiFinite_tensorProduct_of_faithfullyFlat S
