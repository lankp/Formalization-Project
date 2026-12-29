/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Length/RegularLocalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.MoreOnAlgebra.GRing.Henselization
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.MoreOnAlgebra.RegularRingHom
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic

/-!
# Lengths along regular ring maps

Let `R → R'` be a local homomorphism of local rings which is regular (**Stacks 07BZ**) and whose
target is Artinian. The closed fibre `R' / 𝔪_R R'` is then a regular ring which is local and
Artinian, hence a field, so `𝔪_R R' = 𝔪_{R'}`, and the length identity of **Stacks 02M1** gives
`length_R R = length_{R'} R'`.

Localizing a regular map `C → A` with Noetherian target at a minimal prime `𝔭` of `A` yields such a
homomorphism `C_𝔮 → A_𝔭` with `𝔮 = 𝔭 ∩ C` (**Stacks 07C0**), so the two local rings have the same
length. For a Noetherian local G-ring `C` the completion map `C → C^∧` is regular, and the
multiplicity of an irreducible component of `Spec C` therefore agrees with the multiplicity of
every irreducible component of `Spec C^∧` lying over it. This is the commutative-algebra core of
**Stacks 0DRD**.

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

end
