/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PushforwardRegularity/OpenStalkExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import SchemeTheory.Divisors.PushforwardRegularity.Basic

/-!
# Flatness under an isomorphism of rings

Let `R ≃ R'` be an isomorphism of commutative rings and let `N` be a module over both, compatibly.
If `N` is flat over `R`, then it is flat over `R'`.

## Main results

* `DCAG.RingTheory.Flat.flat_of_ringEquiv`
-/

@[expose] public section

universe u

namespace DCAG.RingTheory.Flat

/-- If `e : R ≃+* R'` and a module carries actions of both rings that agree through `e`, then
flatness over `R` implies flatness over `R'`. -/
lemma flat_of_ringEquiv {R R' N : Type u} [CommRing R] [CommRing R'] [AddCommGroup N]
    [Module R N] [Module R' N] (e : R ≃+* R')
    (hcompat : ∀ (a : R) (n : N), a • n = e a • n) [Module.Flat R N] :
    Module.Flat R' N := by
  let _ : Algebra R' R := (e.symm : R' →+* R).toAlgebra
  have halg : ∀ (b : R') (x : R), b • x = e.symm b * x := fun _ _ => rfl
  have hflatRR' : Module.Flat R' R := by
    refine Module.Flat.of_linearEquiv (R := R') (N := R) (M := R')
      { toFun := e, invFun := e.symm, map_add' := e.map_add
        map_smul' := fun b x => by
          exact (map_mul e _ x).trans (congrArg (· * e x) (e.apply_symm_apply b))
        left_inv := e.symm_apply_apply, right_inv := e.apply_symm_apply }
  let _ : IsScalarTower R' R N := ⟨fun b x n => by
    rw [halg b x, hcompat (e.symm b * x) n, map_mul, e.apply_symm_apply, mul_smul,
      hcompat x n]⟩
  exact Module.Flat.trans R' R N

end DCAG.RingTheory.Flat

end

open DCAG.AlgebraicGeometry.PushforwardRegularity
