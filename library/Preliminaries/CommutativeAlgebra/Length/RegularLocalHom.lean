/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Length/RegularLocalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-!
# The fibre ring at a maximal ideal

`Ideal.quotientMapRingEquivFiber`: for an `R`-algebra `R'` and a maximal ideal `m` of `R`, the
isomorphism of `R' ⧸ m R'` with the fibre ring `κ(m) ⊗_R R'`.

## References

* [Stacks Project, Tag 0DRD](https://stacks.math.columbia.edu/tag/0DRD)
* [Stacks Project, Tag 02M1](https://stacks.math.columbia.edu/tag/02M1)
* [Stacks Project, Tag 07C0](https://stacks.math.columbia.edu/tag/07C0)
-/

@[expose] public noncomputable section

open IsLocalRing
open scoped TensorProduct

universe u v

/-- The quotient of an `R`-algebra `R'` by the extension of a maximal ideal `𝔪` of `R` is the
fibre `κ(𝔪) ⊗[R] R'` of `R'` over `𝔪`. -/
def Ideal.quotientMapRingEquivFiber {R : Type u} {R' : Type v} [CommRing R] [CommRing R']
    [Algebra R R'] (m : Ideal R) [m.IsMaximal] :
    R' ⧸ m.map (algebraMap R R') ≃+* m.Fiber R' :=
  let e : (R ⧸ m) ≃ₐ[R] m.ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom R (R ⧸ m) m.ResidueField)
      m.bijective_algebraMap_quotient_residueField
  ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot R' m).toRingEquiv.trans
    (Algebra.TensorProduct.comm R R' (R ⧸ m)).toRingEquiv).trans
    (Algebra.TensorProduct.congr e AlgEquiv.refl).toRingEquiv
