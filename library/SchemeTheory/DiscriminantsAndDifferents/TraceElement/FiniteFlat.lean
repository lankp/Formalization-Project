/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/TraceElement/FiniteFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatBaseChange
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement

/-!
# The trace element of a finite flat algebra

A finite algebra `A → B` factors through itself: the identity makes `Spec B → Spec B` an open
immersion, so `DCAG.Discriminant.selfFactorization` is a finite-open factorization with
intermediate algebra `B`, and the relative dualizing module it presents is
`Hom_A(B, A) ⊗_B B`. When moreover `B` is flat over a Noetherian `A`, the ordinary trace
functional `x ↦ Tr(x ·)` of the finite projective algebra `B`, tensored with `1`, is an
element of that module, and this file shows that it is a trace element in the sense of
Tag 0BT6.

The verification is the computation of the trace of multiplication on a direct factor. After a
base change `A₁` and a decomposition `A₁ ⊗_A B ≃ C × D` with `C` finite over `A₁`, the
intermediate algebra of the base-changed factorization is `A₁ ⊗_A B` itself, so the
restriction of the trace element to `C` is the `A₁`-trace of the element of `A₁ ⊗_A B`
corresponding to `(c, 0)`. That trace is computed by conjugating multiplication along the
decomposition and splitting off the second factor, where multiplication by `0` has trace `0`.

## Main definitions

* `DCAG.Discriminant.selfFactorization`: the finite-open factorization of a finite algebra
  through itself.

## References

* [Stacks Project, Tag 0BT8](https://stacks.math.columbia.edu/tag/0BT8)
* [Stacks Project, Tag 0BT6](https://stacks.math.columbia.edu/tag/0BT6)
-/

@[expose] public noncomputable section

open scoped TensorProduct

universe u v x y z

namespace DCAG.Discriminant

attribute [local instance] algebraDualModule

/-- The finite-open factorization of a finite algebra through itself. The second map is the
identity, so it induces the identity on spectra and every away localization along it is
bijective. -/
def selfFactorization (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] : FiniteOpenFactorization.{u, v, v} A B where
  middle := B
  commRingMiddle := inferInstance
  algebraMiddle := inferInstance
  algebraTarget := inferInstance
  scalarTower := inferInstance
  finite_middle := inferInstance
  isOpenEmbedding_comap := by
    change Topology.IsOpenEmbedding (fun x : PrimeSpectrum B => x)
    exact ⟨.id, IsOpenMap.id.isOpen_range⟩
  awayMap_bijective := by
    intro g _
    refine ⟨?_, ?_⟩
    · rw [Localization.awayMap_injective_iff]
      intro a ha
      exact ⟨0, by simpa using ha⟩
    · rw [Localization.awayMap_surjective_iff]
      intro a
      exact ⟨a, 0, by simp⟩

end DCAG.Discriminant

end
