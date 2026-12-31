/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/TraceElement/FiniteFlat.lean
StacksFrontier/AlgebraicGeometry/Different/TheDifferent/DedekindComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.DiscriminantsAndDifferents.DualizingModule

/-!
# The factorization of a finite algebra through itself

A finite algebra `A → B` factors through `B` itself. The relative dualizing module of this
factorization is `Hom_A(B, A)`.

## Main definitions

* `DCAG.Discriminant.selfFactorization`: the finite-open factorization of a finite algebra through
  itself.
* `DCAG.Discriminant.selfFactorizationDualEquiv`: the relative dualizing module of a finite algebra
  factored through itself is the dual `Hom_A(B, A)`.

## References

* [Stacks Project, Tag 0BSZ](https://stacks.math.columbia.edu/tag/0BSZ)
* [Stacks Project, Tag 0BT8](https://stacks.math.columbia.edu/tag/0BT8)
-/

@[expose] public noncomputable section

universe u v x y z

open scoped TensorProduct
open scoped TensorProduct

namespace DCAG.Discriminant

attribute [local instance] algebraDualModule

/-- The finite-open factorization of a finite algebra through itself. -/
def selfFactorization (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] : FiniteOpenFactorization.{u, v, v} A B where
  middle := B
  commRingMiddle := inferInstance
  algebraMiddle := inferInstance
  algebraTarget := inferInstance
  scalarTower := inferInstance
  finite_middle := inferInstance
  isOpenEmbedding_comap := by
    change Topology.IsOpenEmbedding (fun x : PrimeSpectrum B ↦ x)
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

namespace DCAG.Discriminant

attribute [local instance] algebraDualModule

section Algebraic

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- The relative dualizing module of a finite algebra factored through itself is the dual
`Hom_A(B, A)`. -/
def selfFactorizationDualEquiv [Module.Finite A B] :
    dualizingModule (selfFactorization A B) ≃ₗ[B] Module.Dual A B := by
  let eAdd : (Module.Dual A B ⊗[B] B) ≃+ Module.Dual A B :=
    (TensorProduct.comm B (Module.Dual A B) B).toAddEquiv.trans
      (TensorProduct.lid B (Module.Dual A B)).toAddEquiv
  refine { toAddEquiv := eAdd, map_smul' := fun c x ↦ ?_ }
  change TensorProduct.lid B (Module.Dual A B)
      ((TensorProduct.comm B (Module.Dual A B) B).toAddEquiv
        ((TensorProduct.comm B (Module.Dual A B) B).toAddEquiv.symm
          (c • (TensorProduct.comm B (Module.Dual A B) B).toAddEquiv x))) = _
  exact (congrArg _ (AddEquiv.apply_symm_apply _ _)).trans (map_smul (TensorProduct.lid B _) c _)

end Algebraic

end DCAG.Discriminant
