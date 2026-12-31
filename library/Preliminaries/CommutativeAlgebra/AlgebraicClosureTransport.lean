/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/FieldTheory/AlgebraicClosureTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Fields.AlgebraicClosure

/-!
# Relative algebraic closedness and ring isomorphisms

## Main results

* `IsAlgClosedIn.of_ringEquiv_square`: being algebraically closed in an extension is preserved by
  isomorphisms of both fields.

## References

* [Stacks Project, Tag 037I](https://stacks.math.columbia.edu/tag/037I)
-/

@[expose] public section

universe u

/-- If `k` is algebraically closed in `K` and the extension `K'/k'` is isomorphic to `K/k`, then
`k'` is algebraically closed in `K'`. -/
theorem IsAlgClosedIn.of_ringEquiv_square {k K k' K' : Type u} [Field k] [Field K] [Field k']
    [Field K'] [Algebra k K] [Algebra k' K'] (eBase : k ≃+* k') (eTop : K ≃+* K')
    (hcompat : ∀ a, eTop (algebraMap k K a) = algebraMap k' K' (eBase a))
    (h : IsAlgClosedIn k K) : IsAlgClosedIn k' K' := by
  let : Algebra k K' := ((algebraMap k' K').comp eBase.toRingHom).toAlgebra
  let eTopAlg : K ≃ₐ[k] K' := { eTop with commutes' := hcompat }
  have hcustom : IsAlgClosedIn k K' := by
    refine eq_bot_iff.2 fun x hx ↦ ?_
    have hy : eTopAlg.symm x ∈ (⊥ : IntermediateField k K) :=
      h ▸ mem_algebraicClosure_iff.2 ((isAlgebraic_algHom_iff eTopAlg.toAlgHom
        eTopAlg.injective).mp (by simpa using mem_algebraicClosure_iff.1 hx))
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hy
    exact ⟨a, by simpa using congrArg eTopAlg ha⟩
  refine eq_bot_iff.2 fun x hx ↦ ?_
  have hcomp : (algebraMap k K').comp eBase.symm.toRingHom =
      (RingHom.id K').comp (algebraMap k' K') := by
    ext a
    exact congrArg (algebraMap k' K') (eBase.apply_symm_apply a)
  have hx : x ∈ (⊥ : IntermediateField k K') :=
    hcustom ▸ mem_algebraicClosure_iff.2 ((isAlgebraic_ringHom_iff_of_comp_eq (f := eBase.symm)
      (g := RingHom.id K') (RingHom.injective _) hcomp).2 (mem_algebraicClosure_iff.1 hx))
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 hx
  exact ⟨eBase a, ha⟩
